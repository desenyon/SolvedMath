import Coherent
#print QP.sgn
#print QP.gamma
#print QP.coeff
#print QP.mixed
#print QP.phi
#print QP.bistochastic
#print QP.bh
#print QP.sand
#print QP.flipped
#check QP.bh_positive
#check QP.gamma_step
#check QP.evalT_eq
#check QP.phi_gamma
#print Slice.Positive
#print Slice.Hered
#print Slice.compMap
#print Slice.core
#check Slice.hereditary
#check Slice.gm_comp
#check Slice.gm_expand
#check Slice.two
#check Slice.gm_spike
#print Shift.R
#print Shift.A
#print Shift.G
#print Shift.mark
#print Shift.Q
#print Shift.base
#print Shift.raw
#print Shift.extMap
#print Shift.weight
#print Shift.pre
#print Shift.mask
#print Shift.corner
#print Shift.amp
#print Shift.CP
#print Shift.background
#print Shift.kraus
#print Shift.root
#print Shift.u
#print Shift.v
#print Shift.tune
#print Shift.rate
#print Shift.small
#print Shift.move
#print Shift.noncentral
#check Shift.instability
#check Shift.asymptotic
#check Shift.shift_failure
#check Shift.A_good
#check Shift.adj_A
#check Shift.grid
#check Shift.formula
#check Shift.increase
#check Shift.lift_eval
#check Shift.normalized
#check Shift.decomposition
#check Shift.formula_phi
#check Shift.negative_rate
#check Shift.single_cp
#check Shift.shift_formula
#check Shift.shift_value
#print axioms QP.total_cast
#print axioms QP.evalT_eq
#print axioms QP.cm_entry
#print axioms QP.cm_mul
#print axioms QP.cm_star
#print axioms QP.cm_real
#print axioms QP.cm_J
#print axioms QP.sand_single
#print axioms QP.block_psd
#print axioms QP.block_exp
#print axioms QP.block_entry
#print axioms QP.j4_ok
#print axioms QP.phi_gamma
#print axioms QP.sum_heads
#print axioms QP.lift_sign
#print axioms QP.gamma_step
#print axioms QP.gamma_zero
#print axioms QP.rank_mul
#print axioms QP.complement
#print axioms QP.bh_rank
#print axioms QP.bh_positive
#print axioms Slice.align
#print axioms Slice.gm_four
#print axioms Slice.gm_trans
#print axioms Slice.gm_swap
#print axioms Slice.gm_fourth
#print axioms Slice.gm_third
#print axioms Slice.gm_out
#print axioms Slice.expand
#print axioms Slice.gm_in
#print axioms Slice.gm_comp
#print axioms Slice.add_sum
#print axioms Slice.send_good
#print axioms Slice.send_pos
#print axioms Slice.send_entry
#print axioms Slice.coeff_ext
#print axioms Slice.marginal
#print axioms Slice.comp_coef
#print axioms Slice.gm_expand
#print axioms Slice.bars_minor
#print axioms Slice.data_ok
#print axioms Slice.core_eq
#print axioms Slice.core_pos
#print axioms Slice.core_value
#print axioms Slice.adj_data
#print axioms Slice.adj_core
#print axioms Shift.lift_head
#print axioms Shift.lift_tail
#print axioms Shift.pa
#print axioms Shift.pb
#print axioms Shift.pi0
#print axioms Shift.pj
#print axioms Shift.ps
#print axioms Shift.plus0
#print axioms Shift.pluss
#print axioms Shift.op_entry
#print axioms Shift.trim
#print axioms Shift.jumped
#print axioms Shift.short
#print axioms Shift.factor
#print axioms Shift.one_column
#print axioms Shift.gamma_diff
#print axioms Shift.uv
#print axioms Shift.cf_zero
#print axioms Shift.cf_step
#print axioms Shift.cf
#print axioms Shift.gm
#print axioms Slice.exp3
#print axioms Slice.exp4
#print axioms Slice.exp1
#print axioms Slice.exp2
#print axioms Slice.comp_comp
#print axioms Slice.hereditary
#print axioms Slice.core_good
#print axioms Slice.sand_valid
#print axioms Slice.flipped_valid
#print axioms Slice.sand_good
#print axioms Slice.flipped_good
#print axioms Shift.wedge_eval
#print axioms Shift.wedge_four
#print axioms Shift.five
#print axioms Shift.co_entry
#print axioms Shift.A_entry
#print axioms Shift.G_entry
#print axioms Shift.A_pos
#print axioms Shift.G_pos
#print axioms Shift.A_value
#print axioms Shift.adj_az
#print axioms Shift.adj_A
#print axioms Shift.gm_three_A
#print axioms Shift.A_good
#print axioms Shift.single_cp
#print axioms Shift.single_pos
#print axioms Shift.mul_sand
#print axioms Shift.comp_sand
#print axioms Shift.decomposition
#print axioms Shift.preserved_background
#print axioms Shift.violates
#print axioms Shift.instability
#print axioms Shift.op_zero
#print axioms Shift.corner_good
#print axioms Shift.corner_pos
#print axioms Shift.closed_diff
#print axioms Shift.lift_eval
#print axioms Shift.rate_eq
#print axioms Shift.asymptotic
#print axioms Shift.support
#print axioms Shift.start
#print axioms Shift.row_start
#print axioms Shift.diagonal_symm
#print axioms Shift.head_sum
#print axioms Shift.row
#print axioms Shift.col
#print axioms Shift.normalized
#print axioms Slice.minors
#print axioms Slice.preserves_sum
#print axioms Slice.preserves_star
#print axioms Slice.conjugate_entry
#print axioms Slice.pos_comp
#print axioms Slice.psingle
#print axioms Slice.slice_pos
#print axioms Slice.trace_pair
#print axioms Slice.gm_id
#print axioms Shift.tune_pos
#print axioms Shift.reduced
#print axioms Shift.formula_phi
#print axioms Shift.denom_pos
#print axioms Shift.limit_bound
#print axioms Shift.negative_rate
#print axioms Shift.along
#print axioms Shift.increase
#print axioms Shift.small_good
#print axioms Shift.marg_a
#print axioms Shift.small_bst
#print axioms Shift.shift_formula
#print axioms Shift.shift_value
#print axioms Shift.shift_failure
#print axioms Slice.spike_comp
#print axioms Slice.comp_add
#print axioms Slice.comp_scale
#print axioms Slice.spike_entry
#print axioms Slice.proj_entry
#print axioms Slice.gm_point
#print axioms Slice.full
#print axioms Slice.spike_zero
#print axioms Slice.gm_spike
#print axioms Slice.add_spike
#print axioms Slice.gm_scale
#print axioms Slice.scale_good
#print axioms Slice.gm_det
#print axioms Slice.small
#print axioms Slice.gm_vanish
#print axioms Slice.gm_excess
#print axioms Shift.dc_nn
#print axioms Shift.base_good
#print axioms Shift.base_pos
#print axioms Shift.base_entry
#print axioms Shift.Q_entry
#print axioms Shift.grid
#print axioms Shift.at_nodes
#print axioms Shift.one_line
#print axioms Shift.formula
#print axioms Slice.gm_three
#print axioms Slice.good_three
#print axioms Slice.two_eval
#print axioms Slice.two_diag
#print axioms Slice.two
#print axioms Shift.root_pos
#print axioms Shift.u_pos
#print axioms Shift.v_pos
#print axioms Shift.sq
#print axioms Shift.equations
#print axioms Shift.raw_pos
#print axioms Shift.raw_entry
#print axioms Shift.scaled_entry
#print axioms Shift.tail_entry
#print axioms Shift.cancel
#print axioms Shift.diag_head
#print axioms Shift.diag_input
