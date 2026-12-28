#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Lift.no_two Lift.integral Lift.fractional Independent.family Independent.restrict_sum Independent.costs Independent.counterexample Lift.subtotal Lift.sum_w Lift.by_seed Lift.balance Lift.exact_w Lift.feasible Lift.dim_span Lift.aug Lift.vanish Lift.criterion Lift.linear_iff Lift.bound Lift.test Lift.capacity Lift.kernel Lift.flipped Lift.flip_sum Lift.two Lift.blue Lift.obstruction Lift.no_pair Lift.line_rel Lift.both_rel Lift.red Lift.missing Lift.not_red Lift.upper Lift.lower Lift.relation Lift.cost_zero Lift.selected Lift.even_star Lift.covered Lift.triple Lift.twice Lift.eq_of_zero Lift.proj.pairs Lift.proj.last Lift.proj.zero Lift.proj.oneExtra Lift.total Lift.count Lift.supported Lift.incidence Lift.necessary > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
