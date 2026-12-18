#!/bin/zsh
P=/Users/mark/.claude/jobs/f96eef8d/tmp/perf; cd $P
L=$HOME/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin/lean; M=/Users/mark/.claude/jobs/f96eef8d/tmp/m11/gate/modules
out=$P/measurements.tsv; echo -e "engine\tlabel\trep\treal\tuser\tsys\tmaxrss\tload1\tverdict" > $out
m() { local engine=$1 label=$2; shift 2
  for rep in 1 2 3 4 5; do
    local load=$(sysctl -n vm.loadavg | awk '{print $2}')
    /usr/bin/time -l -o $P/t.txt "$@" > $P/o.txt 2>&1
    local v=$(tail -1 $P/o.txt | cut -c1-40)
    local real=$(awk '/real/{print $1}' $P/t.txt) user=$(awk '/real/{print $3}' $P/t.txt) sys=$(awk '/real/{print $5}' $P/t.txt) rss=$(awk '/maximum resident/{print $1}' $P/t.txt)
    echo -e "$engine\t$label\t$rep\t$real\t$user\t$sys\t$rss\t$load\t$v" >> $out
  done; }
I=(env LEAN_PATH=$M $L --run Run.lean); N=($P/native/rcfg2)
for e in interp native; do
  if [ $e = interp ]; then C=("${I[@]}"); else C=("${N[@]}"); fi
  m $e "startup (no command)" "${C[@]}" none
  m $e "on_body: decode the caller alone (flat)" "${C[@]}" decode-function on_body_caller_flat.ir
  m $e "on_body: provider verification and summary" "${C[@]}" dispatch-summary on_body_provider.ir
  m $e "on_body: full invocation replay" "${C[@]}" invocation on_body.ir
  m $e "nested: feed_impl summary" "${C[@]}" dispatch-summary nested_feed.ir
  m $e "nested: g summary (verifies feed_impl)" "${C[@]}" dispatch-summary nested_g.ir
  m $e "nested: h summary (verifies g, feed_impl)" "${C[@]}" dispatch-summary nested_h.ir
  m $e "nested: g invocation replay" "${C[@]}" invocation nested_g.ir
  m $e "nested: h invocation replay" "${C[@]}" invocation nested_h.ir
  m $e "nested: f invocation replay" "${C[@]}" invocation nested_f.ir
done
# a function-level profile of the compiled replay
for i in 1 2 3; do $P/native/rcfg2 invocation on_body.ir > /dev/null & pid=$!; sleep 0.1; sample $pid 3 -file $P/sample-$i.txt > /dev/null 2>&1; wait $pid; done
echo done
