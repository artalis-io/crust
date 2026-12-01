// Standalone interpreter for range obligations on one backing allocation.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

namespace {
using Size = std::uint64_t;
struct Span {
    Size start, count;
    bool fits(Size limit) const {
        return start <= limit && count <= limit - start;
    }
    bool overlaps(Span b) const {
        if (!count || !b.count) return false;
        return start <= b.start ? b.start - start < count : start - b.start < b.count;
    }
};
struct Loan {
    Size gen;
    Span span;
    bool exclusive;
};
struct Operation {
    std::string code;
    std::vector<Size> args;
};
std::optional<Operation> parse(const std::string& token) {
    std::istringstream in(token);
    Operation op;
    if (!std::getline(in,op.code,',')) return {};
    std::string num;
    while (std::getline(in,num,',')) {
        Size n;
        auto end = num.data()+num.size();
        auto parsed = std::from_chars(num.data(), end, n);
        if (parsed.ec != std::errc{} || parsed.ptr != end) return {};
        op.args.push_back(n);
    }
    if (token.back()==',') return {};
    return op;
}

struct State {
    Size extent = 8, used = 6, gen = 0, fresh = 0;
    bool live = true;
    std::map<Size,Loan> loans;
    std::optional<Size> callback;

    bool compatible(Span r, bool write) const {
        for (const auto& entry : loans) {
            const auto& l = entry.second;
            if ((write || l.exclusive) && r.overlaps(l.span)) return false;
        }
        return true;
    }
    bool issue(Span r,bool exclusive,bool temporary) {
        if (!r.fits(used) || !compatible(r,exclusive) || callback ||
            fresh == std::numeric_limits<Size>::max()) return false;
        loans.emplace(fresh,Loan{gen,r,exclusive});
        if (temporary) callback=fresh;
        ++fresh;
        return true;
    }
    bool remaining(Size n) const {
        for (const auto& entry : loans)
            if (!entry.second.span.fits(n)) return false;
        return true;
    }
    bool apply(const Operation& op) {
        const auto& k=op.code;
        const auto& a=op.args;
        if (!live) return false;
        if ((k=="read" || k=="through") && a.size()==3) {
            auto i=loans.find(a[0]);
            return (!callback || *callback==a[0]) && i!=loans.end() && i->second.gen==gen &&
                   (k=="read" || i->second.exclusive) && Span{a[1],a[2]}.fits(i->second.span.count);
        }
        if (k=="exit" && a.empty() && callback) {
            loans.erase(*callback);
            callback.reset();
            return true;
        }
        if (callback) return false;
        if ((k=="share" || k=="exclusive" || k=="enter") && a.size()==2)
            return issue({a[0],a[1]},k=="exclusive",k=="enter");
        if (k=="end" && a.size()==1) return loans.erase(a[0])==1;
        if (k=="sub" && a.size()==3) {
            auto i=loans.find(a[0]);
            if (i==loans.end() || !Span{a[1],a[2]}.fits(i->second.span.count)) return false;
            auto l=i->second;
            loans.erase(i);
            return issue({l.span.start+a[1],a[2]},l.exclusive,false);
        }
        if (k=="write" && a.size()==2)
            return Span{a[0],a[1]}.fits(used) && compatible({a[0],a[1]},true);
        if (k=="move" && a.size()==3) {
            Span src{a[0],a[1]}, dst{a[2],a[1]};
            return src.fits(used) && dst.fits(used) && compatible(src,false) && compatible(dst,true);
        }
        if (k=="append" && a.size()==1 && a[0]<=extent-used) {
            used+=a[0];
            return true;
        }
        if (k=="trim" && a.size()==1 && a[0]<=used && remaining(a[0])) {
            used=a[0];
            return true;
        }
        if (k=="compact" && a.size()==1 && a[0]<=used) {
            if (!a[0]) return true;
            Size n=used-a[0];
            if (!remaining(n) || !compatible({a[0],n},false) || !compatible({0,n},true))
                return false;
            used=n;
            return true;
        }
        if ((k=="replace" || k=="fail") && a.size()==1 && a[0]>0 && used<=a[0] && loans.empty()) {
            if (k=="replace") {
                if (gen==std::numeric_limits<Size>::max()) return false;
                extent=a[0];
                ++gen;
            }
            return true;
        }
        if (k=="destroy" && a.empty() && loans.empty()) {
            live=false;
            extent=used=0;
            return true;
        }
        return false;
    }
    void observe(std::ostream& out) const {
        out << live << ',' << extent << ',' << used << ',' << gen << ',' << fresh << ',';
        if (callback) out << *callback;
        else out << '-';
        for (const auto& [id,l]:loans)
            out << '/' << id << ',' << l.gen << ',' << l.span.start << ',' << l.span.count << ',' << l.exclusive;
    }
};
}

int main() {
    std::string line;
    while (std::getline(std::cin,line)) {
        if (line.size()>8192) return 2;
        std::istringstream in(line);
        std::string token;
        State state;
        bool first=true;
        while (in>>token) {
            if (!first) std::cout << ';';
            first=false;
            auto op=parse(token);
            if (!op || !state.apply(*op)) {
                std::cout << "reject";
                break;
            }
            state.observe(std::cout);
        }
        std::cout << '\n';
    }
}
