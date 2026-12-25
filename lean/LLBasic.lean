import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The functions of the scalar master equation

`n = D - 2` is the dimension of the horizon space (any real number here), `K` its curvature, `μ` the mass parameter, `γ` the eigenvalue of the
scalar harmonic; `T` and `f` are functions of the radius. The names are those of the paper. A prime in the paper is `deriv` here.
-/

open Filter
open scoped Topology

namespace Lovelock

/-- The numbers `n, K, μ, γ` and the functions `T, f` of the radius. -/
structure Data where
  /-- `n = D - 2`, the dimension of the horizon space -/
  n : ℝ
  /-- the curvature of the horizon space -/
  K : ℝ
  /-- the mass parameter -/
  μ : ℝ
  /-- the eigenvalue of the scalar harmonic on the horizon space -/
  γ : ℝ
  /-- the function `T` of Takahashi and Soda -/
  T : ℝ → ℝ
  /-- the function `f` in the metric `-f dt² + dr²/f + r² g_K` -/
  f : ℝ → ℝ

namespace Data

variable (D : Data)

/-- `H = m + n(n+1)μ/(2T)` with `m = γ - nK`. -/
noncomputable def H (r : ℝ) : ℝ := D.γ - D.n * D.K + D.n * (D.n + 1) * D.μ / (2 * D.T r)

/-- `h = H T / (r √T')`. -/
noncomputable def h (r : ℝ) : ℝ := D.H r * D.T r / (r * √(deriv D.T r))

/-- `q = H f' / (H f' - 2 H' f)`. -/
noncomputable def q (r : ℝ) : ℝ := D.H r * deriv D.f r / (D.H r * deriv D.f r - 2 * deriv D.H r * D.f r)

/-- `S₀ = f h' / h`. -/
noncomputable def S₀ (r : ℝ) : ℝ := D.f r * (deriv D.h r / D.h r)

/-- `S = f h' / h + (γ / (n r)) (1 - q)`, the function of the deformation. -/
noncomputable def S (r : ℝ) : ℝ := D.f r * (deriv D.h r / D.h r) + D.γ / (D.n * r) * (1 - D.q r)

/-- The scalar potential of Takahashi and Soda in the form (5) of the paper: `V = (2γf/(nr)) (rh)'/(rh) - f S₀' + S₀²`. -/
noncomputable def V (r : ℝ) : ℝ :=
  2 * D.γ * D.f r / (D.n * r) * (deriv (fun s => s * D.h s) r / (r * D.h r)) - D.f r * deriv D.S₀ r + D.S₀ r ^ 2

/-- The assumptions at one radius `r > 0`: `T` is three times continuously differentiable at `r`, `T > 0`, `T' > 0`, `f` is differentiable near `r`,
and the field equation (2) of the paper, `r f' = 2f - 2K + (n+1)μ/T`, holds near `r`. -/
structure Reg (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ContDiffAt ℝ 3 D.T r
  T_pos : 0 < D.T r
  T'_pos : 0 < deriv D.T r
  f_diff : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ D.f s
  fe : ∀ᶠ s in 𝓝 r, s * deriv D.f s = 2 * D.f s - 2 * D.K + (D.n + 1) * D.μ / D.T s

variable {D} {r : ℝ}

/-- The assumptions hold at every point of an open set on which `T` is `C³`, `T > 0`, `T' > 0`, `f` is differentiable and (2) holds. -/
theorem reg_of_isOpen {U : Set ℝ} (hU : IsOpen U) (h0 : ∀ r ∈ U, 0 < r) (hT : ContDiffOn ℝ 3 D.T U) (hT0 : ∀ r ∈ U, 0 < D.T r)
    (hT1 : ∀ r ∈ U, 0 < deriv D.T r) (hf : DifferentiableOn ℝ D.f U)
    (hfe : ∀ r ∈ U, r * deriv D.f r = 2 * D.f r - 2 * D.K + (D.n + 1) * D.μ / D.T r) (hr : r ∈ U) : D.Reg r where
  pos := h0 r hr
  smooth := hT.contDiffAt (hU.mem_nhds hr)
  T_pos := hT0 r hr
  T'_pos := hT1 r hr
  f_diff := Filter.eventually_of_mem (hU.mem_nhds hr) fun _ hs => hf.differentiableAt (hU.mem_nhds hs)
  fe := Filter.eventually_of_mem (hU.mem_nhds hr) hfe

namespace Reg

theorem hasDerivAt_T (hD : D.Reg r) : HasDerivAt D.T (deriv D.T r) r := (hD.smooth.differentiableAt (by norm_num)).hasDerivAt

theorem contDiffAt_T' (hD : D.Reg r) : ContDiffAt ℝ 2 (deriv D.T) r := by
  obtain ⟨u, hu, h⟩ := hD.smooth.contDiffOn' (m := 3) le_rfl (by simp)
  have h' : ContDiffOn ℝ 3 D.T u := by simpa using h.2
  exact (h'.deriv_of_isOpen (m := 2) hu (by norm_num)).contDiffAt (hu.mem_nhds h.1)

theorem hasDerivAt_T' (hD : D.Reg r) : HasDerivAt (deriv D.T) (deriv (deriv D.T) r) r :=
  (hD.contDiffAt_T'.differentiableAt (by norm_num)).hasDerivAt

theorem differentiableAt_T'' (hD : D.Reg r) : DifferentiableAt ℝ (deriv (deriv D.T)) r := by
  obtain ⟨u, hu, h⟩ := hD.contDiffAt_T'.contDiffOn' (m := 2) le_rfl (by simp)
  have h' : ContDiffOn ℝ 2 (deriv D.T) u := by simpa using h.2
  exact ((h'.deriv_of_isOpen (m := 1) hu (by norm_num)).contDiffAt (hu.mem_nhds h.1)).differentiableAt (by norm_num)

/-- The assumptions at `r` hold at all points near `r`. -/
theorem eventually (hD : D.Reg r) : ∀ᶠ s in 𝓝 r, D.Reg s := by
  filter_upwards [eventually_gt_nhds hD.pos, hD.smooth.eventually (by simp), hD.hasDerivAt_T.continuousAt.eventually_const_lt hD.T_pos,
    hD.hasDerivAt_T'.continuousAt.eventually_const_lt hD.T'_pos, eventually_eventually_nhds.mpr hD.f_diff,
    eventually_eventually_nhds.mpr hD.fe] with s h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩

theorem hasDerivAt_f (hD : D.Reg r) : HasDerivAt D.f (deriv D.f r) r := hD.f_diff.self_of_nhds.hasDerivAt

theorem fe_self (hD : D.Reg r) : r * deriv D.f r = 2 * D.f r - 2 * D.K + (D.n + 1) * D.μ / D.T r := hD.fe.self_of_nhds

/-- `H' = -n(n+1)μT'/(2T²)`. -/
theorem hasDerivAt_H (hD : D.Reg r) : HasDerivAt D.H (-(D.n * (D.n + 1) * D.μ * deriv D.T r) / (2 * D.T r ^ 2)) r := by
  have h0 := hD.T_pos.ne'
  refine HasDerivAt.congr_deriv (f := D.H) (((hasDerivAt_const r (D.n * (D.n + 1) * D.μ)).div (hD.hasDerivAt_T.const_mul 2)
    (mul_ne_zero two_ne_zero h0)).const_add (D.γ - D.n * D.K)) ?_
  field_simp
  ring

theorem deriv_H (hD : D.Reg r) : deriv D.H r = -(D.n * (D.n + 1) * D.μ * deriv D.T r) / (2 * D.T r ^ 2) := hD.hasDerivAt_H.deriv

/-- The first relation (6) of the paper, solved for `γ`: `γ = H - n(r f' - 2f)/2`. -/
theorem γ_eq (hD : D.Reg r) : D.γ = D.H r - D.n * (r * deriv D.f r - 2 * D.f r) / 2 := by
  have h0 := hD.T_pos.ne'
  rw [hD.fe_self, H]; field_simp; ring

/-- `H'' = H' (T''/T' - 2T'/T)`. -/
theorem hasDerivAt_H' (hD : D.Reg r) :
    HasDerivAt (deriv D.H) (deriv D.H r * (deriv (deriv D.T) r / deriv D.T r - 2 * (deriv D.T r / D.T r))) r := by
  have h0 := hD.T_pos.ne'
  have h1 := hD.T'_pos.ne'
  have e : deriv D.H =ᶠ[𝓝 r] fun s => -(D.n * (D.n + 1) * D.μ * deriv D.T s) / (2 * D.T s ^ 2) := hD.eventually.mono fun s hs => hs.deriv_H
  have a1 : HasDerivAt (fun s => -(D.n * (D.n + 1) * D.μ * deriv D.T s)) (-(D.n * (D.n + 1) * D.μ * deriv (deriv D.T) r)) r :=
    (hD.hasDerivAt_T'.const_mul (D.n * (D.n + 1) * D.μ)).fun_neg
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (a1.div ((hD.hasDerivAt_T.fun_pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0))) e) ?_
  rw [hD.deriv_H]
  push_cast
  field_simp
  ring

/-- The second relation (6) of the paper, solved for `f''`: `f'' = f'/r + 2H'/(n r)`. -/
theorem hasDerivAt_f' (hD : D.Reg r) (hn : D.n ≠ 0) : HasDerivAt (deriv D.f) (deriv D.f r / r + 2 * deriv D.H r / (D.n * r)) r := by
  have h0 := hD.T_pos.ne'
  have hr := hD.pos.ne'
  have e : deriv D.f =ᶠ[𝓝 r] fun s => (2 * D.f s - 2 * D.K + (D.n + 1) * D.μ / D.T s) / s := by
    filter_upwards [hD.fe, eventually_gt_nhds hD.pos] with s h1 h2
    rw [← h1, mul_div_cancel_left₀ _ h2.ne']
  have a1 : HasDerivAt (fun s => (D.n + 1) * D.μ / D.T s) _ r := (hasDerivAt_const r ((D.n + 1) * D.μ)).div hD.hasDerivAt_T h0
  have a2 : HasDerivAt (fun s => 2 * D.f s - 2 * D.K + (D.n + 1) * D.μ / D.T s) _ r :=
    HasDerivAt.fun_add ((hD.hasDerivAt_f.const_mul 2).sub_const (2 * D.K)) a1
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (a2.div (hasDerivAt_id' r) hr) e) ?_
  have h2 := hD.fe_self
  rw [hD.deriv_H]
  rw [← h2]
  field_simp
  ring

/-- `h' / h = H'/H + T'/T - 1/r - T''/(2T')`. -/
theorem hasDerivAt_h (hD : D.Reg r) (hH : D.H r ≠ 0) :
    HasDerivAt D.h (D.h r * (deriv D.H r / D.H r + deriv D.T r / D.T r - 1 / r - deriv (deriv D.T) r / (2 * deriv D.T r))) r := by
  have h0 := hD.T_pos.ne'
  have hr := hD.pos.ne'
  have hw : √(deriv D.T r) ≠ 0 := (Real.sqrt_pos.mpr hD.T'_pos).ne'
  have h1 := (hD.hasDerivAt_H.differentiableAt.hasDerivAt.mul hD.hasDerivAt_T).div ((hasDerivAt_id' r).mul (hD.hasDerivAt_T'.sqrt hD.T'_pos.ne'))
    (mul_ne_zero hr hw)
  refine HasDerivAt.congr_deriv (f := D.h) h1 ?_
  have e : deriv D.T r = √(deriv D.T r) ^ 2 := (Real.sq_sqrt hD.T'_pos.le).symm
  obtain ⟨w, hwd⟩ : ∃ w, w = √(deriv D.T r) := ⟨_, rfl⟩
  simp only [Pi.mul_apply, h]
  rw [← hwd] at hw e ⊢
  rw [e]
  field_simp
  ring

theorem h_ne_zero (hD : D.Reg r) (hH : D.H r ≠ 0) : D.h r ≠ 0 :=
  div_ne_zero (mul_ne_zero hH hD.T_pos.ne') (mul_ne_zero hD.pos.ne' (Real.sqrt_pos.mpr hD.T'_pos).ne')

theorem deriv_h_div (hD : D.Reg r) (hH : D.H r ≠ 0) :
    deriv D.h r / D.h r = deriv D.H r / D.H r + deriv D.T r / D.T r - 1 / r - deriv (deriv D.T) r / (2 * deriv D.T r) := by
  rw [(hD.hasDerivAt_h hH).deriv]; field_simp [hD.h_ne_zero hH]

theorem eventually_H_ne_zero (hD : D.Reg r) (hH : D.H r ≠ 0) : ∀ᶠ s in 𝓝 r, D.H s ≠ 0 := hD.hasDerivAt_H.continuousAt.eventually_ne hH

theorem differentiableAt_S₀ (hD : D.Reg r) (hH : D.H r ≠ 0) : DifferentiableAt ℝ D.S₀ r := by
  have e : D.S₀ =ᶠ[𝓝 r] fun s => D.f s * (deriv D.H s / D.H s + deriv D.T s / D.T s - 1 / s - deriv (deriv D.T) s / (2 * deriv D.T s)) := by
    filter_upwards [hD.eventually, hD.eventually_H_ne_zero hH] with s h1 h2
    rw [S₀, h1.deriv_h_div h2]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  refine hD.hasDerivAt_f.differentiableAt.mul ((((hD.hasDerivAt_H'.differentiableAt.div hD.hasDerivAt_H.differentiableAt hH).add
    (hD.hasDerivAt_T'.differentiableAt.div hD.hasDerivAt_T.differentiableAt hD.T_pos.ne')).sub
    ((differentiableAt_const 1).div differentiableAt_id hD.pos.ne')).sub
    (hD.differentiableAt_T''.div (hD.hasDerivAt_T'.differentiableAt.const_mul 2) (mul_ne_zero two_ne_zero hD.T'_pos.ne')))

theorem deriv_mul_h_div (hD : D.Reg r) (hH : D.H r ≠ 0) :
    deriv (fun s => s * D.h s) r / (r * D.h r) = deriv D.H r / D.H r + deriv D.T r / D.T r - deriv (deriv D.T) r / (2 * deriv D.T r) := by
  have h1 := (hasDerivAt_id' r).mul (hD.hasDerivAt_h hH)
  have h2 : deriv (fun s => s * D.h s) r = _ := h1.deriv
  have h3 := hD.h_ne_zero hH
  have hr := hD.pos.ne'
  rw [h2, div_eq_iff (mul_ne_zero hr h3)]
  field_simp
  ring

end Reg
end Data
end Lovelock
