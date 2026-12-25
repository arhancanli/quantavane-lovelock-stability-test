import LLIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Signs outside the horizon (Lemma 1 of the paper), and convexity of `1/T`
-/

open Set Filter
open scoped Topology

namespace Lovelock

/-- The exterior `r ≥ rh` of a static hole and one scalar harmonic, in terms of `T` and `f`:
`n > 0`, `γ > 0`, `γ > nK`; the local assumptions `Reg` at every `r ≥ rh` (they contain `T' > 0`, which is (H2), and the field equation (2));
`f(rh) = 0 < f'(rh)` and `f > 0` for `r > rh`; `f'/r` has a limit `L ≥ 0` (in the paper `L = -2ψ∞`) and `r T'/T² → 0` for `r → ∞`.
For a solution of a Lovelock theory these facts are proved in `LLLovelock`. -/
structure Exterior (D : Data) (rh L : ℝ) : Prop where
  n_pos : 0 < D.n
  γ_pos : 0 < D.γ
  nK_lt : D.n * D.K < D.γ
  reg : ∀ r, rh ≤ r → D.Reg r
  f_hor : D.f rh = 0
  f'_hor : 0 < deriv D.f rh
  f_pos : ∀ r, rh < r → 0 < D.f r
  L_nonneg : 0 ≤ L
  lim_f' : Tendsto (fun r => deriv D.f r / r) atTop (𝓝 L)
  lim_T : Tendsto (fun r => r * deriv D.T r / D.T r ^ 2) atTop (𝓝 0)

namespace Exterior

variable {D : Data} {rh L r : ℝ}

theorem f_nonneg (h : Exterior D rh L) (hr : rh ≤ r) : 0 ≤ D.f r := by
  rcases hr.eq_or_lt with e | e
  · rw [← e, h.f_hor]
  · exact (h.f_pos r e).le

theorem T_mono (h : Exterior D rh L) : MonotoneOn D.T (Ici rh) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici rh) (fun r hr => (h.reg r hr).hasDerivAt_T.continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ici]; exact fun r hr => (h.reg r (le_of_lt hr)).hasDerivAt_T.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; exact fun r hr => (h.reg r (le_of_lt hr)).T'_pos.le

/-- For `μ ≥ 0`: `H ≥ m = γ - nK`. -/
theorem m_le_H (h : Exterior D rh L) (hμ : 0 ≤ D.μ) (hr : rh ≤ r) : D.γ - D.n * D.K ≤ D.H r := by
  have h1 := h.n_pos
  have h2 := (h.reg r hr).T_pos
  have h3 : 0 ≤ D.n * (D.n + 1) * D.μ / (2 * D.T r) := by positivity
  rw [Data.H]; linarith

/-- **Lemma 1, first part**: `H > 0` on `[rh, ∞)`, for both signs of `μ`. -/
theorem H_pos (h : Exterior D rh L) (hr : rh ≤ r) : 0 < D.H r := by
  rcases le_total 0 D.μ with hμ | hμ
  · have := h.m_le_H hμ hr; have := h.nK_lt; linarith
  · have h0 := h.reg rh le_rfl
    have hH : 0 < D.H rh := by
      have h1 := h0.γ_eq
      have h2 := mul_pos h.n_pos (mul_pos h0.pos h.f'_hor)
      have h3 := h.γ_pos
      rw [h.f_hor] at h1
      linarith
    have h1 := h0.T_pos
    have h2 := h.T_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
    have h3 : 1 / D.T r ≤ 1 / D.T rh := one_div_le_one_div_of_le h1 h2
    have h4 : D.n * (D.n + 1) / 2 * -D.μ ≥ 0 := by have := h.n_pos; have : 0 ≤ -D.μ := by linarith
                                                   positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : D.H r = D.H rh + (D.n * (D.n + 1) / 2 * -D.μ * (1 / D.T rh) - D.n * (D.n + 1) / 2 * -D.μ * (1 / D.T r)) := by
      have h7 := (h.reg r hr).T_pos.ne'
      have h8 := h1.ne'
      rw [Data.H, Data.H]; field_simp; ring
    linarith

theorem H'_nonpos (h : Exterior D rh L) (hμ : 0 ≤ D.μ) (hr : rh ≤ r) : deriv D.H r ≤ 0 := by
  have h1 := h.n_pos
  have h2 := (h.reg r hr).T_pos
  have h3 := (h.reg r hr).T'_pos
  rw [(h.reg r hr).deriv_H, neg_div, neg_nonpos]
  positivity

/-- **Lemma 1, second part**: `f' > 0` on `[rh, ∞)` if `μ > 0`. This uses `L ≥ 0`, that is `Λ ≤ 0`. -/
theorem f'_pos (h : Exterior D rh L) (hμ : 0 < D.μ) (hr : rh ≤ r) : 0 < deriv D.f r := by
  have hn := h.n_pos
  have hd : ∀ s, rh ≤ s → HasDerivAt (fun s => deriv D.f s / s) (2 * deriv D.H s / (D.n * s ^ 2)) s := by
    intro s hs
    have h0 := (h.reg s hs).pos.ne'
    refine (((h.reg s hs).hasDerivAt_f' hn.ne').div (hasDerivAt_id' s) h0).congr_deriv ?_
    field_simp
    ring
  have hH : ∀ s, rh ≤ s → deriv D.H s < 0 := by
    intro s hs
    have h2 := (h.reg s hs).T_pos
    have h3 := (h.reg s hs).T'_pos
    rw [(h.reg s hs).deriv_H, neg_div, neg_lt_zero]
    positivity
  have hanti : StrictAntiOn (fun s => deriv D.f s / s) (Ici rh) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici rh) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro s hs
    have h0 := (h.reg s (le_of_lt hs)).pos
    have h1 := hH s (le_of_lt hs)
    rw [(hd s (le_of_lt hs)).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have h1 : L ≤ deriv D.f (r + 1) / (r + 1) := by
    refine le_of_tendsto h.lim_f' ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with s hs
    exact hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
  have h2 : deriv D.f (r + 1) / (r + 1) < deriv D.f r / r := hanti (mem_Ici.mpr hr) (mem_Ici.mpr (by linarith)) (by linarith)
  have h3 : 0 < deriv D.f r / r := lt_of_le_of_lt (h.L_nonneg.trans h1) h2
  exact (div_pos_iff_of_pos_right (h.reg r hr).pos).mp h3

/-- The denominator of `q` is positive if `μ > 0`. -/
theorem den_pos (h : Exterior D rh L) (hμ : 0 < D.μ) (hr : rh ≤ r) : 0 < D.H r * deriv D.f r - 2 * deriv D.H r * D.f r := by
  have h1 := mul_pos (h.H_pos hr) (h.f'_pos hμ hr)
  have h2 := mul_nonneg (neg_nonneg.mpr (h.H'_nonpos hμ.le hr)) (h.f_nonneg hr)
  linarith

/-- **Lemma 1, third part**: `0 < q ≤ 1` on `[rh, ∞)` if `μ > 0`. -/
theorem q_mem (h : Exterior D rh L) (hμ : 0 < D.μ) (hr : rh ≤ r) : D.q r ∈ Ioc 0 1 := by
  have h0 := h.den_pos hμ hr
  have h1 := mul_pos (h.H_pos hr) (h.f'_pos hμ hr)
  have h2 := mul_nonneg (neg_nonneg.mpr (h.H'_nonpos hμ.le hr)) (h.f_nonneg hr)
  refine ⟨div_pos h1 h0, ?_⟩
  rw [Data.q, div_le_one h0]
  linarith

/-- The deformed potential is not negative outside the horizon if `μ > 0` and `2T'² - TT'' ≥ 0`. -/
theorem deformed_nonneg (h : Exterior D rh L) (hμ : 0 < D.μ) (hr : rh ≤ r) (hT : 0 ≤ 2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) :
    0 ≤ D.V r + D.f r * deriv D.S r - D.S r ^ 2 :=
  (h.reg r hr).deformed_nonneg h.n_pos h.γ_pos.le (h.f_nonneg hr) (h.H_pos hr).ne' (h.den_pos hμ hr).ne' hT

/-- For `μ ≤ 0` the function `S₀` is enough: `V + f S₀' - S₀² ≥ 0` if `2T'² - TT'' ≥ 0`. -/
theorem deformed₀_nonneg (h : Exterior D rh L) (hμ : D.μ ≤ 0) (hr : rh ≤ r) (hT : 0 ≤ 2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) :
    0 ≤ D.V r + D.f r * deriv D.S₀ r - D.S₀ r ^ 2 := by
  have hR := h.reg r hr
  have h0 := hR.pos
  have h1 := hR.T_pos
  have h2 := hR.T'_pos
  have h3 := h.n_pos
  have h4 := h.γ_pos
  have h5 := h.H_pos hr
  have h6 := h.f_nonneg hr
  have h7 : 0 ≤ deriv D.H r := by
    have h8 : 0 ≤ -D.μ := by linarith
    have h9 : deriv D.H r = D.n * (D.n + 1) * -D.μ * deriv D.T r / (2 * D.T r ^ 2) := by rw [hR.deriv_H]; ring
    rw [h9]; positivity
  have h8 : deriv D.T r / D.T r - deriv (deriv D.T) r / (2 * deriv D.T r)
      = (2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) / (2 * D.T r * deriv D.T r) := by field_simp
  have h9 : 0 ≤ deriv D.H r / D.H r + deriv D.T r / D.T r - deriv (deriv D.T) r / (2 * deriv D.T r) := by
    rw [add_sub_assoc, h8]; positivity
  rw [Data.Reg.identity₀, hR.deriv_mul_h_div h5.ne']
  positivity

end Exterior

/-- `1/T` is convex on `(a, ∞)` if and only if `2T'² - TT'' ≥ 0` there (`T` positive and three times continuously differentiable). -/
theorem convexOn_one_div_iff {D : Data} {a : ℝ} (hD : ∀ r, a < r → D.Reg r) :
    ConvexOn ℝ (Ioi a) (fun r => 1 / D.T r) ↔ ∀ r, a < r → 0 ≤ 2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r := by
  have d1 : ∀ r, a < r → HasDerivAt (fun r => 1 / D.T r) (-deriv D.T r / D.T r ^ 2) r := by
    intro r hr
    refine ((hasDerivAt_const r (1 : ℝ)).div (hD r hr).hasDerivAt_T (hD r hr).T_pos.ne').congr_deriv ?_
    ring
  have d2 : ∀ r, a < r → HasDerivAt (deriv fun r => 1 / D.T r) ((2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) / D.T r ^ 3) r := by
    intro r hr
    have h0 := (hD r hr).T_pos.ne'
    have e : (deriv fun r => 1 / D.T r) =ᶠ[𝓝 r] fun s => -deriv D.T s / D.T s ^ 2 := by
      filter_upwards [eventually_gt_nhds hr] with s hs using (d1 s hs).deriv
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq
      ((hD r hr).hasDerivAt_T'.fun_neg.div ((hD r hr).hasDerivAt_T.fun_pow 2) (pow_ne_zero 2 h0)) e) ?_
    push_cast
    field_simp
    ring
  constructor
  · intro hc r hr
    have hm := hc.monotoneOn_deriv fun s hs => (d1 s hs).differentiableAt
    have h1 : 0 ≤ derivWithin (deriv fun r => 1 / D.T r) (Ioi a) r := hm.derivWithin_nonneg
    rw [(d2 r hr).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hr)] at h1
    have h2 : 0 < D.T r ^ 3 := pow_pos (hD r hr).T_pos 3
    rwa [le_div_iff₀ h2, zero_mul] at h1
  · intro hT
    refine convexOn_of_deriv2_nonneg (convex_Ioi a) (fun r hr => (d1 r hr).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [interior_Ioi]; exact fun r hr => (d1 r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; exact fun r hr => (d2 r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro r hr
      have h1 : deriv^[2] (fun r => 1 / D.T r) r = deriv (deriv fun r => 1 / D.T r) r := rfl
      rw [h1, (d2 r hr).deriv]
      exact div_nonneg (hT r hr) (pow_pos (hD r hr).T_pos 3).le

end Lovelock
