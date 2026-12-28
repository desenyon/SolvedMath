#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- LongCycles.invert_jump LongCycles.rotate LongCycles.web_lub Independent.positive_iff Independent.next_iff Independent.oriented Independent.edge_product Independent.quotient_eq Independent.sharp_cycles LongCycles.same_side LongCycles.traverse LongCycles.telescope LongCycles.axial LongCycles.perp_bound LongCycles.spherical LongCycles.quarter_bound LongCycles.K_lower LongCycles.K_formula LongCycles.poly_bound LongCycles.high LongCycles.short_bound LongCycles.low_bound LongCycles.estimate LongCycles.center LongCycles.centered_disk LongCycles.realize LongCycles.reverse_sq LongCycles.disk LongCycles.representation LongCycles.cancel_ratio LongCycles.upper LongCycles.path_angle LongCycles.prod_le LongCycles.round_bound LongCycles.one_sum LongCycles.den_ge LongCycles.den_pos LongCycles.amp_mono LongCycles.reduce LongCycles.amp_low LongCycles.amp_le LongCycles.decomp LongCycles.Lorentz.plane LongCycles.Lorentz.sym LongCycles.plane_spectral LongCycles.Plane.pull LongCycles.Lorentz.pull LongCycles.phase_step LongCycles.polygon_entry LongCycles.polygon_ok LongCycles.polygon_ratio LongCycles.cycle_lub > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
