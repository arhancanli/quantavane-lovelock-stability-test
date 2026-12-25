import LLExample

/-! Prints the definitions, the main statements and the axioms used by every theorem. Not a build target. -/

open Lovelock

#print Lovelock.Data
#print Lovelock.Data.Reg
#print Lovelock.Exterior
#print Lovelock.LovelockHole
#print Lovelock.MasterSolution
#print Lovelock.BoundaryConditions
#print Lovelock.RadialSolution
#print Lovelock.current
#print Lovelock.lovelockData
#print Lovelock.gaussBonnet
#print Lovelock.M
#print Lovelock.Data.H
#print Lovelock.Data.h
#print Lovelock.Data.q
#print Lovelock.Data.S₀
#print Lovelock.Data.S
#print Lovelock.Data.V
#print Lovelock.Data.g

#check @Lovelock.RadialSolution.eq_zero
#check @Lovelock.RadialSolution.eq_zero_Ioo
#check @Lovelock.RadialSolution.integral_identity
#check @Lovelock.Data.identity_on
#check @Lovelock.Data.Reg.identity
#check @Lovelock.Data.Reg.deformed_nonneg_iff
#check @Lovelock.Data.Reg.deformed_nonneg
#check @Lovelock.Exterior.H_pos
#check @Lovelock.Exterior.f'_pos
#check @Lovelock.Exterior.q_mem
#check @Lovelock.convexOn_one_div_iff
#check @Lovelock.no_growing_scalar_mode
#check @Lovelock.no_growing_scalar_mode_of_convex
#check @Lovelock.MasterSolution.simple_form
#check @Lovelock.flux_eq
#check @Lovelock.horizon_of_regular
#check @Lovelock.LovelockHole.exterior
#check @Lovelock.LovelockHole.no_growing_scalar_mode
#check @Lovelock.LovelockHole.convexity_eq
#check @Lovelock.LovelockHole.brane_no_growing_scalar_mode
#check @Lovelock.M_square
#check @Lovelock.M_square_flat
#check @Lovelock.M_square_flat_zero
#check @Lovelock.gaussBonnet_no_growing_scalar_mode
#check @Lovelock.einstein_no_growing_scalar_mode
#check @Lovelock.schwarzschild_exterior
#check @Lovelock.no_growing_vector_mode
#check @Lovelock.no_growing_tensor_mode
#check @Lovelock.V_schwarzschild
#check @Lovelock.einstein_identity

#print axioms Lovelock.eq_zero_of_deriv_nonneg
#print axioms Lovelock.RadialSolution.hasDerivAt_current
#print axioms Lovelock.RadialSolution.eq_zero
#print axioms Lovelock.RadialSolution.eq_zero_Ioi
#print axioms Lovelock.RadialSolution.eq_zero_Ioo
#print axioms Lovelock.RadialSolution.integral_identity
#print axioms Lovelock.Data.reg_of_isOpen
#print axioms Lovelock.Data.Reg.hasDerivAt_T
#print axioms Lovelock.Data.Reg.contDiffAt_T'
#print axioms Lovelock.Data.Reg.hasDerivAt_T'
#print axioms Lovelock.Data.Reg.differentiableAt_T''
#print axioms Lovelock.Data.Reg.eventually
#print axioms Lovelock.Data.Reg.hasDerivAt_f
#print axioms Lovelock.Data.Reg.fe_self
#print axioms Lovelock.Data.Reg.hasDerivAt_H
#print axioms Lovelock.Data.Reg.deriv_H
#print axioms Lovelock.Data.Reg.γ_eq
#print axioms Lovelock.Data.Reg.hasDerivAt_H'
#print axioms Lovelock.Data.Reg.hasDerivAt_f'
#print axioms Lovelock.Data.Reg.hasDerivAt_h
#print axioms Lovelock.Data.Reg.h_ne_zero
#print axioms Lovelock.Data.Reg.deriv_h_div
#print axioms Lovelock.Data.Reg.eventually_H_ne_zero
#print axioms Lovelock.Data.Reg.differentiableAt_S₀
#print axioms Lovelock.Data.Reg.deriv_mul_h_div
#print axioms Lovelock.identity_numbers
#print axioms Lovelock.Data.Reg.hasDerivAt_E
#print axioms Lovelock.Data.Reg.differentiableAt_S
#print axioms Lovelock.Data.Reg.identity
#print axioms Lovelock.Data.Reg.identity₀
#print axioms Lovelock.Data.Reg.deformed_nonneg_iff
#print axioms Lovelock.Data.Reg.deformed_nonneg
#print axioms Lovelock.Data.identity_on
#print axioms Lovelock.Exterior.f_nonneg
#print axioms Lovelock.Exterior.T_mono
#print axioms Lovelock.Exterior.m_le_H
#print axioms Lovelock.Exterior.H_pos
#print axioms Lovelock.Exterior.H'_nonpos
#print axioms Lovelock.Exterior.f'_pos
#print axioms Lovelock.Exterior.den_pos
#print axioms Lovelock.Exterior.q_mem
#print axioms Lovelock.Exterior.deformed_nonneg
#print axioms Lovelock.Exterior.deformed₀_nonneg
#print axioms Lovelock.convexOn_one_div_iff
#print axioms Lovelock.tendsto_ofReal_zero
#print axioms Lovelock.MasterSolution.toRadial
#print axioms Lovelock.MasterSolution.eq_zero_of_deformation
#print axioms Lovelock.BoundaryConditions.current_hor
#print axioms Lovelock.BoundaryConditions.current_inf₀
#print axioms Lovelock.BoundaryConditions.current_inf
#print axioms Lovelock.no_growing_scalar_mode
#print axioms Lovelock.no_growing_scalar_mode_of_convex
#print axioms Lovelock.flux_eq
#print axioms Lovelock.Data.Reg.hasDerivAt_g
#print axioms Lovelock.MasterSolution.simple_form
#print axioms Lovelock.horizon_of_regular
#print axioms Lovelock.contDiff_eval
#print axioms Lovelock.LovelockHole.near
#print axioms Lovelock.LovelockHole.cast_pred
#print axioms Lovelock.LovelockHole.pow_pred
#print axioms Lovelock.LovelockHole.hasDerivAt_pow_mul
#print axioms Lovelock.LovelockHole.hasDerivAt_T
#print axioms Lovelock.LovelockHole.hasDerivAt_T'
#print axioms Lovelock.LovelockHole.convexity_eq
#print axioms Lovelock.LovelockHole.exterior
#print axioms Lovelock.LovelockHole.no_growing_scalar_mode
#print axioms Lovelock.LovelockHole.no_growing_scalar_mode_of_M
#print axioms Lovelock.LovelockHole.μ_pos_of_flat
#print axioms Lovelock.LovelockHole.ψ_mem_of_flat
#print axioms Lovelock.LovelockHole.brane_no_growing_scalar_mode
#print axioms Lovelock.gaussBonnet_eval
#print axioms Lovelock.gaussBonnet_eval₁
#print axioms Lovelock.gaussBonnet_eval₂
#print axioms Lovelock.gaussBonnet_eval₃
#print axioms Lovelock.M_square
#print axioms Lovelock.M_square_flat
#print axioms Lovelock.M_square_flat_zero
#print axioms Lovelock.M_gaussBonnet_nonneg
#print axioms Lovelock.M_einstein
#print axioms Lovelock.gaussBonnet_no_growing_scalar_mode
#print axioms Lovelock.einstein_no_growing_scalar_mode
#print axioms Lovelock.schwarzschild
#print axioms Lovelock.schwarzschild_exterior
#print axioms Lovelock.tendsto_conj_zero
#print axioms Lovelock.current_zero_eq
#print axioms Lovelock.no_growing_vector_mode
#print axioms Lovelock.no_growing_tensor_mode
#print axioms Lovelock.convexOn_T_iff
#print axioms Lovelock.schwarzschildData_deriv_T
#print axioms Lovelock.schwarzschildData_reg
#print axioms Lovelock.V_schwarzschild
#print axioms Lovelock.einstein_identity
