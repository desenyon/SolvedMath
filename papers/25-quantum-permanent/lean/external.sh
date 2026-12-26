#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" QP -- QP.total_cast QP.evalT_eq QP.cm_entry QP.cm_mul QP.cm_star QP.cm_real QP.cm_J QP.sand_single QP.block_psd QP.block_exp QP.block_entry QP.pick_term QP.onto_of_ones QP.linear_product QP.sign_sq QP.polynomialD_eq QP.normalized_mixed QP.j6_ok QP.j4_ok QP.numbers_eq QP.rows QP.cols QP.pad_zero QP.pad_step QP.pad_gamma QP.all_dimensions QP.phi_gamma QP.sum_heads QP.lift_sign QP.gamma_step QP.gamma_zero QP.apart QP.pad_pos QP.pad_apply QP.mask_front QP.mask_back QP.inc_front QP.inc_back QP.pad_ll QP.pad_lr QP.pad_rl QP.pad_rr QP.pad_unital QP.pad_trace QP.pad_bistochastic QP.rank_mul QP.complement QP.bh_rank QP.bh_positive QP.preserves_sum QP.preserves_star QP.conjugate_entry QP.gamma_real QP.phi_real QP.witness_bistochastic QP.scale_term QP.witness_gamma QP.six QP.blend_strict QP.blend_balanced QP.blend_continuous QP.strict_negative QP.jump_zero QP.jump_inj QP.jump_end QP.jump_mask QP.jump_inc QP.jump_cut QP.tail_tensor QP.first QP.raw_value QP.raw_pos QP.raw_entries QP.raw_gamma QP.d_weight QP.witness_entries QP.witness_pos QP.witness_unital QP.trace_unit QP.witness_trace > "$file"
lake check --paranoid --from-export "$file"
