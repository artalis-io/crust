"""Read-only inventory at the registered revision. This is not a discharge checker."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

repo = Path(sys.argv[1])
pin = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"


def git(*args):
    return subprocess.check_output(["git", "-C", repo, *args])


def lines(pattern):
    out = git("grep", "-nE", pattern, pin, "--", "src/*.c").decode().splitlines()
    result = []
    for line in out:
        _, path, number, text = line.split(":", 3)
        result.append(dict(path=path, line=int(number), text=text.strip()))
    return result


calls = [x for x in lines(r"kl_http_response_stream_(begun|open|can_begin)\(")
         if not x["text"].startswith("int kl_http_response_stream_")]
counts = Counter(re.search(r"stream_(begun|open|can_begin)\(", c["text"])[1] for c in calls)
sites = lines(r"kl_http_response_(init|free|reset)\(|memset\(res, 0, sizeof\(\*res\)\)")
sites = [s for s in sites if not s["text"].startswith("memset") or s["path"].endswith("/http_response.c")]
fields = [x for x in lines(r"(\.|->)(headers_sent|stream_ended|body_mode)[[:space:]]*=[^=]")
          if re.search(r"(res->|res\.)(headers_sent|stream_ended|body_mode)", x["text"])]
paths = {x["path"] for x in calls + sites + fields}
paths.update(["docs/contracts/streaming.md", "include/keel/http_response.h", "src/protocols/http/http_response_internal.h"])
hashes = {p: hashlib.sha256(git("show", pin + ":" + p)).hexdigest() for p in sorted(paths)}
print(json.dumps(dict(revision=pin, sha256=hashes, direct_call_counts=counts, direct_calls=calls,
                      construction_and_reset_sites=sites, direct_field_assignments=fields),
                 indent=2, sort_keys=True))
