#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Web.threshold Web.regular_lt Web.actual_gt Independent.factor_eq Independent.ratio_eq Independent.separation Web.c_eq Web.inside Web.df Web.decreasing Web.ci Web.fi Web.zero_mem Web.quarter_mem Web.dH Web.f_neg Web.f_quarter Web.advance Web.tan_est Web.f_low Web.c_bound Web.edge_mem Web.edge_est Web.window Web.slope_band Web.floor_edge Web.H_neg Web.secant Web.trap Web.min_end Web.trap_lower Web.between Web.roll Web.no_three Web.envelope Web.g0 Web.gend Web.gap Web.span_grid Web.sums Web.grid_upper Web.grid_lower Web.log_hi Web.log_lo Web.pairlog Web.log_rate Web.margin Web.combine Web.ray_unit Web.arm_norm Web.arm_moments Web.bead_norm Web.logrow Web.cross_row Web.bead_row Web.cluster_bound Web.clique Web.loops Web.ds Web.dot_flip Web.ds_self Web.dot_le Web.gram_sym Web.rank_three Web.gram_plane Web.disk Web.value Web.arc Web.arc_sum Web.poly_upper Web.triangle_pos Web.triangle_log Web.quotient_log Web.offset_swap Web.row_formula Web.rim_norm Web.rim_dot Web.rim_row Web.decomp Web.plane_spectral Web.points_ball Web.calc_web Web.witness Web.family > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
