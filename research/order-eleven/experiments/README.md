# Order-eleven computation log

The [trial settings](trials.txt) used CaDiCaL 2.1.2 bundled with Lean 4.34.1, one CPU and a 43-second trial limit. The shared CNF had SHA-256 `62434c6f275ff8ef7bd2ff993f7b7737199f42c3857c1de1db5ef26d1a5ab22b`. The two [unsuccessful trials](stopped.txt) yielded no evidence about satisfiability.

[Statistics](runs.txt) give the number of live proof references, live derived clauses, live target literals, live initial clauses, all derived clauses, run identifier and solver options. Live means reachable by tracing references back from the empty clause. [count.cpp](count.cpp) is a diagnostic for this particular CNF with 222,509 input clauses, increasing identifiers and positive RUP hints. It assumes well-formed traces. It performs no proof checking.

The Lean replay uses the `stable` run. It reduced the reference count from 5,119,196 in the default run to 4,395,720. Other settings improve some counts at the expense of others. The full text proof had SHA-256 `76297e802863111e926465aefdd0a8f925781b34ef47408549cd2c6a80d177f9`. Python checked all [675,792 deductions](full-replay.txt) before trimming. A [repeat run](rediscovery.txt) matched the saved reduced trace byte for byte. The Python checker and the Lean proof use different verification procedures.

To recover the full trace from the parent directory with the bundled solver on PATH, use a new temporary directory and Python with assertions enabled.

```sh
tmp=$(mktemp -d)
python3 -B -S - "$tmp" <<'PY'
from pathlib import Path
import sys, verify
verify.emit(verify.instance(), Path(sys.argv[1]) / 'graph.cnf')
PY
cadical --lrat --no-binary --stabilizeonly "$tmp/graph.cnf" "$tmp/full.lrat" || test "$?" = 20
python3 -B -S verify.py "$tmp/full.lrat"
c++ -O2 -std=c++17 experiments/count.cpp -o "$tmp/count"
"$tmp/count" "$tmp/full.lrat"
```

The [literature comparison](literature.txt) repeated [seven searches](../../sources/triangle/refresh.py) on 19 December 2026. No identifier or update time changed relative to the earlier search that day. The [source review](../../sources/triangle/NOTES.md) describes the coverage limits. The [OpenAI math revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676) was unchanged.
