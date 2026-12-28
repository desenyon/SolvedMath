#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Ratios.no_uniform_bound Ratios.unbounded_optima Independent.spectral Independent.original_question Ratios.layer_two Ratios.exists_cap Ratios.quasi_bound Ratios.bias_pos Ratios.tangent Ratios.pair_lower Ratios.log_upper Ratios.ind_upper Ratios.profile_lower Ratios.expandK Ratios.upper Ratios.product_eq Ratios.coeff_sum Ratios.root_off Ratios.form_sum Ratios.form_prod Ratios.phi_eval Ratios.phi_nonpos Ratios.cost_eq Ratios.cost_bounds Ratios.basis_pair Ratios.Normalized.anchor Ratios.Normalized.posW Ratios.Normalized.symW Ratios.Normalized.quasi Ratios.Normalized.le_four Ratios.Normalized.q_eq Ratios.Normalized.q_min Ratios.uniform Ratios.level_sum Ratios.mass_mono Ratios.mass_gap Ratios.layer_linear Ratios.noise_add Ratios.noise_mul Ratios.noise_const Ratios.noise_mono Ratios.noise_ind Ratios.avg_const Ratios.avg_as_noise Ratios.collision Ratios.overlap_sym Ratios.overlap_self Ratios.overlap_le Ratios.overlap_cons Ratios.overlap_mean Ratios.overlap_second Ratios.bias_le Ratios.bias_mean Ratios.bias_var Ratios.pow_sep Ratios.pow_aux Ratios.split_unit Ratios.split_bound Ratios.decomp Ratios.Normalized.plane Ratios.Normalized.sym Ratios.plane_spectral Ratios.normalized_of_plane Ratios.Plane.pull Ratios.Normalized.pull Ratios.bil_cons Ratios.bil_quad Ratios.bil_nonneg Ratios.avg_range Ratios.stability Ratios.cutoff_pos Ratios.price_pos Ratios.small_set Ratios.model_plane Ratios.fpos Ratios.witness_ok Ratios.witness_log Ratios.large > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
