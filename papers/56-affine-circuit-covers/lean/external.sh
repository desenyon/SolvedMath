#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Lines.obstruction Independent.lower_bounds Lines.gap Lines.carry Lines.step Lines.compress Lines.submod Lines.dim_zero Lines.dim_iff Lines.trim Lines.color Lines.number Lines.avoid Lines.reduce Lines.split Lines.init Lines.invariant Lines.expand Lines.indicator Lines.cost Lines.hits Lines.unique Lines.promote Lines.pair Lines.binary Lines.dependent Lines.witness Lines.edges Lines.basic Lines.mono_mul Lines.low_mul Lines.low_one Lines.low_pow Lines.coord Lines.low_form Lines.classes Lines.binom Lines.room Lines.cost_half Lines.count_field Lines.grow Lines.ones Lines.average Lines.translate Lines.half Lines.dim_span Lines.aug Lines.linear_iff Lines.vanish Lines.criterion Lines.combine Lines.free Lines.span_all Lines.large_set > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
