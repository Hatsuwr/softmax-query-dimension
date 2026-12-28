module

public import P09Y.Comparison
public import P09M.List
public import P09Z.Profile

/- Statements of the selected declarations, followed by their axiom reports. -/
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true
#check P09M.H_change
#check P09M.R_change
#check P09M.apply_bound
#check P09M.best_ge
#check P09M.best_le
#check P09M.best_transfer
#check P09M.cardinal
#check P09M.charge_nn
#check P09M.cost_ge
#check P09M.cost_pos
#check P09M.drift_nn
#check P09M.entry_near
#check P09M.exact_readout
#check P09M.expand
#check P09M.first_mass
#check P09M.first_pol
#check P09M.guess_exact
#check P09M.guess_local
#check P09M.ipos
#check P09M.list_exact
#check P09M.list_lipschitz
#check P09M.list_sparse
#check P09M.lower_eq
#check P09M.lower_near
#check P09M.mass_bound
#check P09M.mass_term
#check P09M.near_symm
#check P09M.positive_part
#check P09M.radius_nn
#check P09M.radius_shift
#check P09M.readout_lipschitz
#check P09M.readout_local
#check P09M.recover
#check P09M.remainder
#check P09M.residual
#check P09M.scores_bounded
#check P09M.separate
#check P09M.signed
#check P09M.soft_exact
#check P09M.soft_shift
#check P09M.soft_sparse
#check P09M.soft_zero
#check P09M.tail_le
#check P09M.tail_member
#check P09M.tail_min
#check P09M.tail_nn
#check P09M.transfer
#check P09M.up_at
#check P09M.up_mass
#check P09M.up_pol
#check P09M.whole_near
#check P09M.witness
#check P09M.zero_score
#check P09X.D_control
#check P09X.D_signs
#check P09X.N_first
#check P09X.N_second
#check P09X.U_decreasing
#check P09X.V_gt_r
#check P09X.W_control
#check P09X.W_increasing
#check P09X.W_large
#check P09X.W_slope
#check P09X.W_small
#check P09X.cosh_gt
#check P09X.cosh_sq_r
#check P09X.dU
#check P09X.dW
#check P09X.dcosh
#check P09X.dsinh
#check P09X.dtanh
#check P09X.ell_bounds
#check P09X.ell_eq
#check P09X.ell_product
#check P09X.poly_sinh
#check P09X.poly_tanh
#check P09X.positive
#check P09X.product_deriv
#check P09X.r_eq
#check P09X.r_pos
#check P09X.sinh_cosh
#check P09X.sinh_gt
#check P09X.sinh_pos
#check P09X.slope_eq
#check P09X.slope_lt
#check P09X.tanh_lt
#check P09X.tanh_pos
#check P09X.tanh_strict
#check P09Y.D_partial_signs
#check P09Y.D_second_decreases
#check P09Y.D₀_pos
#check P09Y.D₁_le
#check P09Y.D₁_pos
#check P09Y.J_lt
#check P09Y.N_decomposition
#check P09Y.N_partial_first
#check P09Y.N_partials_second
#check P09Y.N_second_comparison
#check P09Y.N₀_pos
#check P09Y.N₁_le
#check P09Y.N₁_pos
#check P09Y.advance
#check P09Y.beyond
#check P09Y.dD_d
#check P09Y.dD_path
#check P09Y.dD_s
#check P09Y.dD_second
#check P09Y.dN_d_fixed
#check P09Y.dN_s_energy
#check P09Y.dN_s_fixed
#check P09Y.dU_factored
#check P09Y.dlevel_d
#check P09Y.dlevel_h
#check P09Y.dtilt
#check P09Y.energy_level
#check P09Y.first_comparison
#check P09Y.first_leg
#check P09Y.level_d_decreases
#check P09Y.level_gt
#check P09Y.level_h_decreases
#check P09Y.level_pos_shift
#check P09Y.level_recovers
#check P09Y.prefactor_le
#check P09Y.product_slope
#check P09Y.radicand_pos
#check P09Y.rebalancing_quotient
#check P09Y.s_pos
#check P09Y.second_leg
#check P09Y.sinh_as_tanh
#check P09Y.speed_fixed
#check P09Y.tilt_bound
#check P09Y.tilt_eq
#check P09Y.two_legs
#check P09Z.L_pos
#check P09Z.coeff_eq
#check P09Z.conversions
#check P09Z.d_scale
#check P09Z.endpoint_eq
#check P09Z.endpoint_order
#check P09Z.identify
#check P09Z.logit_order
#check P09Z.n_scale
#check P09Z.original_eq
#check P09Z.product_gap
#check P09Z.product_mean

#print axioms P09M.H_change
#print axioms P09M.R_change
#print axioms P09M.apply_bound
#print axioms P09M.best_ge
#print axioms P09M.best_le
#print axioms P09M.best_transfer
#print axioms P09M.cardinal
#print axioms P09M.charge_nn
#print axioms P09M.cost_ge
#print axioms P09M.cost_pos
#print axioms P09M.drift_nn
#print axioms P09M.entry_near
#print axioms P09M.exact_readout
#print axioms P09M.expand
#print axioms P09M.first_mass
#print axioms P09M.first_pol
#print axioms P09M.guess_exact
#print axioms P09M.guess_local
#print axioms P09M.ipos
#print axioms P09M.list_exact
#print axioms P09M.list_lipschitz
#print axioms P09M.list_sparse
#print axioms P09M.lower_eq
#print axioms P09M.lower_near
#print axioms P09M.mass_bound
#print axioms P09M.mass_term
#print axioms P09M.near_symm
#print axioms P09M.positive_part
#print axioms P09M.radius_nn
#print axioms P09M.radius_shift
#print axioms P09M.readout_lipschitz
#print axioms P09M.readout_local
#print axioms P09M.recover
#print axioms P09M.remainder
#print axioms P09M.residual
#print axioms P09M.scores_bounded
#print axioms P09M.separate
#print axioms P09M.signed
#print axioms P09M.soft_exact
#print axioms P09M.soft_shift
#print axioms P09M.soft_sparse
#print axioms P09M.soft_zero
#print axioms P09M.tail_le
#print axioms P09M.tail_member
#print axioms P09M.tail_min
#print axioms P09M.tail_nn
#print axioms P09M.transfer
#print axioms P09M.up_at
#print axioms P09M.up_mass
#print axioms P09M.up_pol
#print axioms P09M.whole_near
#print axioms P09M.witness
#print axioms P09M.zero_score
#print axioms P09X.D_control
#print axioms P09X.D_signs
#print axioms P09X.N_first
#print axioms P09X.N_second
#print axioms P09X.U_decreasing
#print axioms P09X.V_gt_r
#print axioms P09X.W_control
#print axioms P09X.W_increasing
#print axioms P09X.W_large
#print axioms P09X.W_slope
#print axioms P09X.W_small
#print axioms P09X.cosh_gt
#print axioms P09X.cosh_sq_r
#print axioms P09X.dU
#print axioms P09X.dW
#print axioms P09X.dcosh
#print axioms P09X.dsinh
#print axioms P09X.dtanh
#print axioms P09X.ell_bounds
#print axioms P09X.ell_eq
#print axioms P09X.ell_product
#print axioms P09X.poly_sinh
#print axioms P09X.poly_tanh
#print axioms P09X.positive
#print axioms P09X.product_deriv
#print axioms P09X.r_eq
#print axioms P09X.r_pos
#print axioms P09X.sinh_cosh
#print axioms P09X.sinh_gt
#print axioms P09X.sinh_pos
#print axioms P09X.slope_eq
#print axioms P09X.slope_lt
#print axioms P09X.tanh_lt
#print axioms P09X.tanh_pos
#print axioms P09X.tanh_strict
#print axioms P09Y.D_partial_signs
#print axioms P09Y.D_second_decreases
#print axioms P09Y.D₀_pos
#print axioms P09Y.D₁_le
#print axioms P09Y.D₁_pos
#print axioms P09Y.J_lt
#print axioms P09Y.N_decomposition
#print axioms P09Y.N_partial_first
#print axioms P09Y.N_partials_second
#print axioms P09Y.N_second_comparison
#print axioms P09Y.N₀_pos
#print axioms P09Y.N₁_le
#print axioms P09Y.N₁_pos
#print axioms P09Y.advance
#print axioms P09Y.beyond
#print axioms P09Y.dD_d
#print axioms P09Y.dD_path
#print axioms P09Y.dD_s
#print axioms P09Y.dD_second
#print axioms P09Y.dN_d_fixed
#print axioms P09Y.dN_s_energy
#print axioms P09Y.dN_s_fixed
#print axioms P09Y.dU_factored
#print axioms P09Y.dlevel_d
#print axioms P09Y.dlevel_h
#print axioms P09Y.dtilt
#print axioms P09Y.energy_level
#print axioms P09Y.first_comparison
#print axioms P09Y.first_leg
#print axioms P09Y.level_d_decreases
#print axioms P09Y.level_gt
#print axioms P09Y.level_h_decreases
#print axioms P09Y.level_pos_shift
#print axioms P09Y.level_recovers
#print axioms P09Y.prefactor_le
#print axioms P09Y.product_slope
#print axioms P09Y.radicand_pos
#print axioms P09Y.rebalancing_quotient
#print axioms P09Y.s_pos
#print axioms P09Y.second_leg
#print axioms P09Y.sinh_as_tanh
#print axioms P09Y.speed_fixed
#print axioms P09Y.tilt_bound
#print axioms P09Y.tilt_eq
#print axioms P09Y.two_legs
#print axioms P09Z.L_pos
#print axioms P09Z.coeff_eq
#print axioms P09Z.conversions
#print axioms P09Z.d_scale
#print axioms P09Z.endpoint_eq
#print axioms P09Z.endpoint_order
#print axioms P09Z.identify
#print axioms P09Z.logit_order
#print axioms P09Z.n_scale
#print axioms P09Z.original_eq
#print axioms P09Z.product_gap
#print axioms P09Z.product_mean
