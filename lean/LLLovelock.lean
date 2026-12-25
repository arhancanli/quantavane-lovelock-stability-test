import LLMain
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Holes of a Lovelock theory

`W` is the polynomial of the theory, `ψ` the solution of `W(ψ) = μ/r^(n+1)`, `f = K - r²ψ`, `T = r^(n-1) W'(ψ)` (equation (1) of the paper).
From (H1) and (H2) follow the field equation (2), the limits at infinity and so all assumptions `Exterior` of the main theorem.
Then: the formula for `2T'² - TT''` with the polynomial `M` (remark on flat horizons), and Gauss-Bonnet gravity in `D ≥ 6`.
-/

open Set Filter Polynomial
open scoped Topology

namespace Lovelock

theorem contDiff_eval (p : ℝ[X]) : ContDiff ℝ 3 fun x => p.eval x := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using Polynomial.contDiff_aeval (𝕜 := ℝ) p 3

/-- The data `T = r^(n-1) W'(ψ)`, `f = K - r²ψ` of a hole and one scalar harmonic with eigenvalue `γ`. -/
noncomputable def lovelockData (n : ℕ) (K μ γ : ℝ) (W : ℝ[X]) (ψ : ℝ → ℝ) : Data where
  n := n
  K := K
  μ := μ
  γ := γ
  T := fun r => r ^ (n - 1) * W.derivative.eval (ψ r)
  f := fun r => K - r ^ 2 * ψ r

/-- **(H1) and (H2) of the paper** for the polynomial `W` and the function `ψ`, `n = D - 2 ≥ 2`. `ψ` is `C³` at every `r ≥ rh`, and the equation
`W(ψ) = μ/r^(n+1)` holds near every `r ≥ rh` (so also a little inside the horizon; there it only fixes the smooth continuation of `ψ`). -/
structure LovelockHole (n : ℕ) (K μ rh ψinf : ℝ) (W : ℝ[X]) (ψ : ℝ → ℝ) : Prop where
  two_le : 2 ≤ n
  rh_pos : 0 < rh
  smooth : ∀ r, rh ≤ r → ContDiffAt ℝ 3 ψ r
  eqn : ∀ r, rh ≤ r → ∀ᶠ s in 𝓝 r, W.eval (ψ s) = μ / s ^ (n + 1)
  W'_pos : ∀ r, rh ≤ r → 0 < W.derivative.eval (ψ r)
  lim : Tendsto ψ atTop (𝓝 ψinf)
  ψinf_nonpos : ψinf ≤ 0
  W'_inf : 0 < W.derivative.eval ψinf
  f_hor : K - rh ^ 2 * ψ rh = 0
  f'_hor : 0 < deriv (fun r => K - r ^ 2 * ψ r) rh
  f_pos : ∀ r, rh < r → 0 < K - r ^ 2 * ψ r
  no_ghost : ∀ r, rh ≤ r → 0 < deriv (fun r => r ^ (n - 1) * W.derivative.eval (ψ r)) r

/-- The polynomial `M` of the remark on flat horizons, (9) of Takahashi and Soda, arXiv:1108.5041:
`M = n(n-1) W'⁴ - 3n(n+1) W W'' W'² + (n+1)² W² (3W''² - W' W''')`. -/
noncomputable def M (n : ℕ) (W : ℝ[X]) (z : ℝ) : ℝ :=
  n * (n - 1) * W.derivative.eval z ^ 4 - 3 * n * (n + 1) * (W.eval z * W.derivative.derivative.eval z) * W.derivative.eval z ^ 2
    + (n + 1) ^ 2 * W.eval z ^ 2 * (3 * W.derivative.derivative.eval z ^ 2 - W.derivative.eval z * W.derivative.derivative.derivative.eval z)

/-- `r T' = r^(n-1) A(ψ)` with this function `A`. -/
noncomputable def A (n : ℕ) (W : ℝ[X]) (z : ℝ) : ℝ :=
  (n - 1) * W.derivative.eval z - (n + 1) * (W.eval z * W.derivative.derivative.eval z) / W.derivative.eval z

namespace LovelockHole

variable {n : ℕ} {K μ γ rh ψinf : ℝ} {W : ℝ[X]} {ψ : ℝ → ℝ} {r : ℝ}

/-- Near every `r ≥ rh`: `W'(ψ) > 0`, `W(ψ) = μ/r^(n+1)` and `ψ' = -(n+1) W(ψ)/(r W'(ψ))`. -/
theorem near (h : LovelockHole n K μ rh ψinf W ψ) (hr : rh ≤ r) : ∀ᶠ s in 𝓝 r, 0 < s ∧ 0 < W.derivative.eval (ψ s) ∧
    W.eval (ψ s) = μ / s ^ (n + 1) ∧ HasDerivAt ψ (-((n + 1) * W.eval (ψ s)) / (s * W.derivative.eval (ψ s))) s := by
  have h0 := h.rh_pos.trans_le hr
  have h1 : ∀ᶠ s in 𝓝 r, 0 < W.derivative.eval (ψ s) :=
    (W.derivative.continuous.continuousAt.comp (h.smooth r hr).continuousAt).eventually_const_lt (h.W'_pos r hr)
  filter_upwards [eventually_gt_nhds h0, h1, eventually_eventually_nhds.mpr (h.eqn r hr), (h.smooth r hr).eventually (by simp)] with s h2 h3 h4 h5
  have h6 := h2.ne'
  have h7 := h3.ne'
  refine ⟨h2, h3, h4.self_of_nhds, ?_⟩
  have d0 : HasDerivAt ψ (deriv ψ s) s := (h5.differentiableAt (by norm_num)).hasDerivAt
  have d1 : HasDerivAt (fun s => W.eval (ψ s)) (W.derivative.eval (ψ s) * deriv ψ s) s := (W.hasDerivAt (ψ s)).comp s d0
  have d2 : HasDerivAt (fun s : ℝ => μ / s ^ (n + 1)) (-((n + 1) * W.eval (ψ s)) / s) s := by
    refine ((hasDerivAt_const s μ).div (hasDerivAt_pow (n + 1) s) (pow_ne_zero _ h6)).congr_deriv ?_
    rw [h4.self_of_nhds, Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring
  have d3 := d1.unique (d2.congr_of_eventuallyEq h4)
  have d4 : deriv ψ s = -((n + 1) * W.eval (ψ s)) / (s * W.derivative.eval (ψ s)) := by
    rw [eq_div_iff (mul_ne_zero h6 h7)]
    have d5 : deriv ψ s * (s * W.derivative.eval (ψ s)) = (W.derivative.eval (ψ s) * deriv ψ s) * s := by ring
    rw [d5, d3, div_mul_cancel₀ _ h6]
  rwa [d4] at d0

theorem cast_pred (h : LovelockHole n K μ rh ψinf W ψ) : ((n - 1 : ℕ) : ℝ) = n - 1 := by
  rw [Nat.cast_sub (by have := h.two_le; omega)]; simp

theorem pow_pred (h : LovelockHole n K μ rh ψinf W ψ) (s : ℝ) : s ^ (n + 1) = s ^ (n - 1) * s ^ 2 := by
  rw [← pow_add]; congr 1; have := h.two_le; omega

/-- The derivative of `s^(n-1) F(s)`. -/
theorem hasDerivAt_pow_mul (h : LovelockHole n K μ rh ψinf W ψ) {s F' : ℝ} {F : ℝ → ℝ} (hs : 0 < s) (hF : HasDerivAt F F' s) :
    HasDerivAt (fun s => s ^ (n - 1) * F s) (s ^ (n - 1) / s * ((n - 1) * F s + s * F')) s := by
  refine ((hasDerivAt_pow (n - 1) s).mul hF).congr_deriv ?_
  have e : s ^ (n - 1) = s ^ (n - 1 - 1) * s := by rw [← pow_succ]; congr 1; have := h.two_le; omega
  have hs' := hs.ne'
  rw [h.cast_pred, e]
  field_simp

/-- `T' = r^(n-2) A(ψ)`, near every `r ≥ rh`. -/
theorem hasDerivAt_T (h : LovelockHole n K μ rh ψinf W ψ) (hr : rh ≤ r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (lovelockData n K μ γ W ψ).T (s ^ (n - 1) / s * A n W (ψ s)) s := by
  filter_upwards [h.near hr] with s hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have d1 : HasDerivAt (fun s => W.derivative.eval (ψ s)) _ s := (W.derivative.hasDerivAt (ψ s)).comp s h4
  refine HasDerivAt.congr_deriv (f := (lovelockData n K μ γ W ψ).T) (h.hasDerivAt_pow_mul h1 d1) ?_
  have h5 := h1.ne'
  have h6 := h2.ne'
  rw [A]
  field_simp
  ring

theorem hasDerivAt_T' (h : LovelockHole n K μ rh ψinf W ψ) (hr : rh ≤ r) :
    HasDerivAt (deriv (lovelockData n K μ γ W ψ).T)
      (r ^ (n - 1) / r ^ 2 * ((n - 2) * A n W (ψ r) - (n + 1) * W.eval (ψ r) / W.derivative.eval (ψ r)
        * (-(2 * W.derivative.derivative.eval (ψ r)) - (n + 1) * (W.eval (ψ r) * W.derivative.derivative.derivative.eval (ψ r) / W.derivative.eval (ψ r)
          - W.eval (ψ r) * W.derivative.derivative.eval (ψ r) ^ 2 / W.derivative.eval (ψ r) ^ 2)))) r := by
  obtain ⟨h1, h2, h3, h4⟩ := (h.near hr).self_of_nhds
  have h5 := h1.ne'
  have h6 := h2.ne'
  have d0 : HasDerivAt (fun s => W.eval (ψ s)) _ r := (W.hasDerivAt (ψ r)).comp r h4
  have d1 : HasDerivAt (fun s => W.derivative.eval (ψ s)) _ r := (W.derivative.hasDerivAt (ψ r)).comp r h4
  have d2 : HasDerivAt (fun s => W.derivative.derivative.eval (ψ s)) _ r := (W.derivative.derivative.hasDerivAt (ψ r)).comp r h4
  have dA : HasDerivAt (fun s => A n W (ψ s)) _ r := (d1.const_mul ((n : ℝ) - 1)).fun_sub (((d0.fun_mul d2).const_mul ((n : ℝ) + 1)).fun_div d1 h6)
  have e : deriv (lovelockData n K μ γ W ψ).T =ᶠ[𝓝 r] fun s => s ^ (n - 1) * (A n W (ψ s) / s) := by
    filter_upwards [h.hasDerivAt_T (γ := γ) hr] with s hs
    rw [hs.deriv]; ring
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (h.hasDerivAt_pow_mul h1 (dA.fun_div (hasDerivAt_id' r) h5)) e) ?_
  simp only [A]
  field_simp
  ring

/-- **The formula of the remark on flat horizons**, for every `K`: `2T'² - TT'' = (r^(2n-4)/W'(ψ)²) M(ψ)`. -/
theorem convexity_eq (h : LovelockHole n K μ rh ψinf W ψ) (hr : rh ≤ r) :
    2 * deriv (lovelockData n K μ γ W ψ).T r ^ 2 - (lovelockData n K μ γ W ψ).T r * deriv (deriv (lovelockData n K μ γ W ψ).T) r
      = r ^ (2 * n - 4) / W.derivative.eval (ψ r) ^ 2 * M n W (ψ r) := by
  obtain ⟨h1, h2, h3, h4⟩ := (h.near hr).self_of_nhds
  have h5 := h1.ne'
  have h6 := h2.ne'
  have e : r ^ (n - 1) * r ^ (n - 1) = r ^ (2 * n - 4) * r ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; have := h.two_le; omega
  have e' : r ^ (2 * n - 4) = r ^ (n - 1) * r ^ (n - 1) / r ^ 2 := by rw [e]; field_simp
  rw [(h.hasDerivAt_T (γ := γ) hr).self_of_nhds.deriv, (h.hasDerivAt_T' hr).deriv, e']
  simp only [lovelockData, A, M]
  field_simp
  ring

/-- **(H1), (H2) imply the assumptions of the main theorem**, with `L = -2ψ∞`. In particular the field equation (2) of the paper is proved here
from `W(ψ) = μ/r^(n+1)`. -/
theorem exterior (h : LovelockHole n K μ rh ψinf W ψ) (hγ : 0 < γ) (hK : n * K < γ) : Exterior (lovelockData n K μ γ W ψ) rh (-2 * ψinf) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h.two_le
  have hf : ∀ r, rh ≤ r → ∀ᶠ s in 𝓝 r, HasDerivAt (lovelockData n K μ γ W ψ).f
      (-(2 * s * ψ s) + s * ((n + 1) * W.eval (ψ s) / W.derivative.eval (ψ s))) s := by
    intro r hr
    filter_upwards [h.near hr] with s hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine HasDerivAt.congr_deriv (f := (lovelockData n K μ γ W ψ).f) (((hasDerivAt_pow 2 s).fun_mul h4).const_sub K) ?_
    have h5 := h1.ne'
    have h6 := h2.ne'
    push_cast
    field_simp
    ring
  have hW : Tendsto (fun r => W.eval (ψ r)) atTop (𝓝 (W.eval ψinf)) := (W.continuous.tendsto _).comp h.lim
  have hW1 : Tendsto (fun r => W.derivative.eval (ψ r)) atTop (𝓝 (W.derivative.eval ψinf)) := (W.derivative.continuous.tendsto _).comp h.lim
  have hW2 : Tendsto (fun r => W.derivative.derivative.eval (ψ r)) atTop (𝓝 (W.derivative.derivative.eval ψinf)) :=
    (W.derivative.derivative.continuous.tendsto _).comp h.lim
  have hW0 : W.eval ψinf = 0 := by
    have h1 : Tendsto (fun r : ℝ => μ / r ^ (n + 1)) atTop (𝓝 0) := (tendsto_pow_atTop (Nat.succ_ne_zero n)).const_div_atTop μ
    refine tendsto_nhds_unique hW (h1.congr' ?_)
    filter_upwards [eventually_ge_atTop rh] with r hr using ((h.eqn r hr).self_of_nhds).symm
  refine
    { n_pos := by show (0 : ℝ) < n; linarith
      γ_pos := hγ
      nK_lt := hK
      reg := ?_
      f_hor := h.f_hor
      f'_hor := h.f'_hor
      f_pos := h.f_pos
      L_nonneg := by have := h.ψinf_nonpos; linarith
      lim_f' := ?_
      lim_T := ?_ }
  · intro r hr
    have h0 := h.rh_pos.trans_le hr
    refine ⟨h0, ?_, mul_pos (pow_pos h0 _) (h.W'_pos r hr), h.no_ghost r hr, (hf r hr).mono fun s hs => hs.differentiableAt, ?_⟩
    · exact (contDiffAt_id.pow (n - 1)).mul ((contDiff_eval W.derivative).contDiffAt.comp r (h.smooth r hr))
    · filter_upwards [hf r hr, h.near hr] with s hs hs'
      obtain ⟨h1, h2, h3, h4⟩ := hs'
      have h5 := h1.ne'
      have h6 := h2.ne'
      have h7 : s ^ (n - 1) ≠ 0 := pow_ne_zero _ h5
      rw [hs.deriv, h3, h.pow_pred]
      simp only [lovelockData]
      field_simp
      ring
  · have h1 := (h.lim.const_mul (-2)).add (((hW.const_mul ((n : ℝ) + 1)).div hW1 h.W'_inf.ne'))
    rw [hW0, mul_zero, zero_div, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop rh] with r hr
    have h2 := (h.rh_pos.trans_le hr).ne'
    rw [(hf r hr).self_of_nhds.deriv]
    simp only [Pi.div_apply]
    field_simp
  · have h1 := (((hW1.const_mul ((n : ℝ) - 1)).sub (((hW.mul hW2).const_mul ((n : ℝ) + 1)).div hW1 h.W'_inf.ne')).div
      (hW1.pow 2) (pow_ne_zero 2 h.W'_inf.ne'))
    have h2 : Tendsto (fun r : ℝ => 1 / r ^ (n - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by have := h.two_le; omega)).const_div_atTop 1
    have h3 := h1.mul h2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop rh] with r hr
    have h4 := (h.rh_pos.trans_le hr).ne'
    have h5 := (h.W'_pos r hr).ne'
    have h6 : r ^ (n - 1) ≠ 0 := pow_ne_zero _ h4
    rw [(h.hasDerivAt_T (γ := γ) hr).self_of_nhds.deriv]
    simp only [Pi.div_apply, lovelockData, A]
    field_simp

/-- **Theorem 1(a)** for a hole of a Lovelock theory with (H1), (H2), `ψ∞ ≤ 0`, and one scalar harmonic with `γ > max(nK, 0)`: if `1/T` is convex on
`(rh, ∞)`, the scalar master equation has no solution with `Re σ > 0` and the boundary conditions of a growing mode, except zero. -/
theorem no_growing_scalar_mode (h : LovelockHole n K μ rh ψinf W ψ) (hγ : 0 < γ) (hK : n * K < γ)
    (hT : ConvexOn ℝ (Ioi rh) fun r => 1 / (r ^ (n - 1) * W.derivative.eval (ψ r))) {σ : ℂ} {Ψ Ψ' : ℝ → ℂ}
    (hΨ : MasterSolution (lovelockData n K μ γ W ψ) rh σ Ψ Ψ') (hb : BoundaryConditions (lovelockData n K μ γ W ψ) rh Ψ Ψ')
    (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 :=
  no_growing_scalar_mode_of_convex (h.exterior hγ hK) hT hΨ hb hσ

/-- The same with the condition on the theory: `M ≥ 0` at all values `ψ(r)`, `r > rh`. -/
theorem no_growing_scalar_mode_of_M (h : LovelockHole n K μ rh ψinf W ψ) (hγ : 0 < γ) (hK : n * K < γ) (hM : ∀ r, rh < r → 0 ≤ M n W (ψ r))
    {σ : ℂ} {Ψ Ψ' : ℝ → ℂ} (hΨ : MasterSolution (lovelockData n K μ γ W ψ) rh σ Ψ Ψ')
    (hb : BoundaryConditions (lovelockData n K μ γ W ψ) rh Ψ Ψ') (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 := by
  refine Lovelock.no_growing_scalar_mode (h.exterior hγ hK) (fun r hr => ?_) hΨ hb hσ
  have h0 := h.rh_pos.trans hr
  rw [h.convexity_eq hr.le]
  exact mul_nonneg (div_nonneg (pow_nonneg h0.le _) (sq_nonneg _)) (hM r hr)

/-- For a flat horizon, `K = 0`: `μ > 0`. -/
theorem μ_pos_of_flat (h : LovelockHole n 0 μ rh ψinf W ψ) : 0 < μ := by
  have hE := h.exterior (γ := 1) one_pos (by simp)
  have h0 := hE.reg rh le_rfl
  have h1 := h0.fe_self
  have h2 := mul_pos h0.pos hE.f'_hor
  have h3 := h0.T_pos
  rw [h1, hE.f_hor] at h2
  have h4 : 0 < ((n : ℝ) + 1) * μ / (lovelockData n 0 μ 1 W ψ).T rh := by
    have h5 : (2 : ℝ) * 0 - 2 * 0 + ((n : ℝ) + 1) * μ / (lovelockData n 0 μ 1 W ψ).T rh
      = ((n : ℝ) + 1) * μ / (lovelockData n 0 μ 1 W ψ).T rh := by ring
    rw [← h5]; exact h2
  have h6 : 0 < ((n : ℝ) + 1) * μ := (div_pos_iff_of_pos_right h3).mp h4
  exact pos_of_mul_pos_right h6 (by positivity)

/-- For a flat horizon the values `ψ(r)`, `r > rh`, lie between `ψ∞` and `0`. -/
theorem ψ_mem_of_flat (h : LovelockHole n 0 μ rh ψinf W ψ) (hr : rh < r) : ψ r ∈ Ioo ψinf 0 := by
  have hμ := h.μ_pos_of_flat
  have hd : ∀ s, rh ≤ s → HasDerivAt ψ (-((n + 1) * W.eval (ψ s)) / (s * W.derivative.eval (ψ s))) s ∧
      -((n + 1) * W.eval (ψ s)) / (s * W.derivative.eval (ψ s)) < 0 := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := (h.near hs).self_of_nhds
    refine ⟨h4, ?_⟩
    rw [neg_div, neg_lt_zero, h3]
    positivity
  have hanti : StrictAntiOn ψ (Ici rh) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici rh) (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro s hs
    rw [(hd s (le_of_lt hs)).1.deriv]
    exact (hd s (le_of_lt hs)).2
  constructor
  · have h1 : ψinf ≤ ψ (r + 1) := by
      refine le_of_tendsto h.lim ?_
      filter_upwards [eventually_ge_atTop (r + 1)] with s hs
      exact hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
    exact h1.trans_lt (hanti (mem_Ici.mpr hr.le) (mem_Ici.mpr (by linarith)) (by linarith))
  · have h1 := h.f_pos r hr
    have h2 : 0 < r ^ 2 := pow_pos (h.rh_pos.trans hr) 2
    by_contra h3
    have h4 := mul_nonneg h2.le (not_lt.mp h3)
    linarith

/-- **Black branes** (remark on flat horizons, the direction that is formalised): if `K = 0` and `M ≥ 0` on `(ψ∞, 0)`, a condition on the theory
alone, there is no growing solution of the scalar master equation, for every `μ` and every momentum `γ = k² > 0`. -/
theorem brane_no_growing_scalar_mode (h : LovelockHole n 0 μ rh ψinf W ψ) (hγ : 0 < γ) (hM : ∀ z ∈ Ioo ψinf 0, 0 ≤ M n W z)
    {σ : ℂ} {Ψ Ψ' : ℝ → ℂ} (hΨ : MasterSolution (lovelockData n 0 μ γ W ψ) rh σ Ψ Ψ')
    (hb : BoundaryConditions (lovelockData n 0 μ γ W ψ) rh Ψ Ψ') (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 :=
  h.no_growing_scalar_mode_of_M hγ (by simpa using hγ) (fun _ hr => hM _ (h.ψ_mem_of_flat hr)) hΨ hb hσ

end LovelockHole

/-- The polynomial of Einstein-Gauss-Bonnet gravity, `W = ψ + αψ² - λ`; `α = 0` is Einstein gravity. -/
noncomputable def gaussBonnet (α l : ℝ) : ℝ[X] := X + C α * X ^ 2 - C l

section gaussBonnet

variable (n : ℕ) (α l z : ℝ)

theorem gaussBonnet_eval : (gaussBonnet α l).eval z = z + α * z ^ 2 - l := by simp [gaussBonnet]

theorem gaussBonnet_eval₁ : (gaussBonnet α l).derivative.eval z = 1 + 2 * α * z := by simp [gaussBonnet]; ring

theorem gaussBonnet_eval₂ : (gaussBonnet α l).derivative.derivative.eval z = 2 * α := by simp [gaussBonnet]; ring

theorem gaussBonnet_eval₃ : (gaussBonnet α l).derivative.derivative.derivative.eval z = 0 := by simp [gaussBonnet]

/-- **The perfect square in `D = 6`** (`n = 4`): `M = 3 (2W'² - 5WW'')²` for every Gauss-Bonnet theory, with or without cosmological constant. -/
theorem M_square : M 4 (gaussBonnet α l) z = 3 * (2 * (1 + 2 * α * z) ^ 2 - 5 * ((z + α * z ^ 2 - l) * (2 * α))) ^ 2 := by
  rw [M, gaussBonnet_eval, gaussBonnet_eval₁, gaussBonnet_eval₂, gaussBonnet_eval₃]; push_cast; ring

/-- For `λ = 0` this is `12 (-1 + αψ + α²ψ²)²`, equation (61) of Takahashi and Soda, arXiv:1008.1618, with `a₂ = α/3`. -/
theorem M_square_flat : M 4 (gaussBonnet α 0) z = 12 * (-1 + α * z + α ^ 2 * z ^ 2) ^ 2 := by
  rw [M_square]; ring

/-- **The zero of the square**: for `λ = 0` and on the branch `1 + 2αψ > 0`, `M = 0` exactly at `(α/3) ψ = (√5 - 1)/6`. So `M` is not positive
everywhere, it is only not negative. -/
theorem M_square_flat_zero (h : 0 < 1 + 2 * α * z) : M 4 (gaussBonnet α 0) z = 0 ↔ α / 3 * z = (√5 - 1) / 6 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : 0 ≤ √5 := Real.sqrt_nonneg 5
  rw [M_square_flat, mul_eq_zero, or_iff_right (by norm_num : (12 : ℝ) ≠ 0), pow_eq_zero_iff two_ne_zero]
  constructor
  · intro h1
    have h2 : (2 * (α * z) + 1 - √5) * (2 * (α * z) + 1 + √5) = 0 := by linear_combination 4 * h1 - h5
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · intro h1
    have h2 : α * z = (√5 - 1) / 2 := by linarith
    have h3 : -1 + α * z + α ^ 2 * z ^ 2 = -1 + α * z + (α * z) ^ 2 := by ring
    rw [h3, h2]
    linear_combination h5 / 4

/-- For a Gauss-Bonnet theory `M ≥ 0` in all dimensions `D ≥ 6`. -/
theorem M_gaussBonnet_nonneg {n : ℕ} (hn : 4 ≤ n) : 0 ≤ M n (gaussBonnet α l) z := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [M, gaussBonnet_eval, gaussBonnet_eval₁, gaussBonnet_eval₂, gaussBonnet_eval₃]
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + 2 * α * z) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (z + α * z ^ 2 - l) * (2 * α) := ⟨_, rfl⟩
  have e : (n : ℝ) * (n - 1) * (1 + 2 * α * z) ^ 4 - 3 * n * (n + 1) * ((z + α * z ^ 2 - l) * (2 * α)) * (1 + 2 * α * z) ^ 2
      + (n + 1) ^ 2 * (z + α * z ^ 2 - l) ^ 2 * (3 * (2 * α) ^ 2 - (1 + 2 * α * z) * 0)
      = 3 * ((n + 1) * b - n * a / 2) ^ 2 + n * (n - 4) / 4 * a ^ 2 := by rw [ha, hb]; ring
  rw [e]
  have h1 : 0 ≤ (n : ℝ) * (n - 4) / 4 := by
    have : 0 ≤ (n : ℝ) - 4 := by linarith
    positivity
  positivity

/-- For Einstein gravity `M = n(n-1)`. -/
theorem M_einstein : M n (gaussBonnet 0 l) z = n * (n - 1) := by
  rw [M, gaussBonnet_eval, gaussBonnet_eval₁, gaussBonnet_eval₂, gaussBonnet_eval₃]; ring

end gaussBonnet

variable {n : ℕ} {K μ γ rh ψinf α l : ℝ} {ψ : ℝ → ℝ} {σ : ℂ} {Ψ Ψ' : ℝ → ℂ}

/-- **Gauss-Bonnet holes in `D ≥ 6`**, both signs of `α`, every `K`, with (H1), (H2) and `ψ∞ ≤ 0`: no growing solution of the scalar master equation. -/
theorem gaussBonnet_no_growing_scalar_mode (hn : 4 ≤ n) (h : LovelockHole n K μ rh ψinf (gaussBonnet α l) ψ) (hγ : 0 < γ) (hK : n * K < γ)
    (hΨ : MasterSolution (lovelockData n K μ γ (gaussBonnet α l) ψ) rh σ Ψ Ψ')
    (hb : BoundaryConditions (lovelockData n K μ γ (gaussBonnet α l) ψ) rh Ψ Ψ') (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 :=
  h.no_growing_scalar_mode_of_M hγ hK (fun _ _ => M_gaussBonnet_nonneg α l _ hn) hΨ hb hσ

/-- **Einstein gravity** in every dimension `D ≥ 4` (Corollary 4 of the paper): no growing solution of the scalar master equation. -/
theorem einstein_no_growing_scalar_mode (h : LovelockHole n K μ rh ψinf (gaussBonnet 0 l) ψ) (hγ : 0 < γ) (hK : n * K < γ)
    (hΨ : MasterSolution (lovelockData n K μ γ (gaussBonnet 0 l) ψ) rh σ Ψ Ψ')
    (hb : BoundaryConditions (lovelockData n K μ γ (gaussBonnet 0 l) ψ) rh Ψ Ψ') (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 := by
  refine h.no_growing_scalar_mode_of_M hγ hK (fun r _ => ?_) hΨ hb hσ
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h.two_le
  rw [M_einstein]
  nlinarith

/-- **The assumptions can be satisfied**: the Schwarzschild hole in `D = 4` with horizon radius `1`, `f = 1 - 1/r`, `ψ = 1/r³`, `μ = 1`. -/
theorem schwarzschild : LovelockHole 2 1 1 1 0 (gaussBonnet 0 0) fun r => 1 / r ^ 3 := by
  have e1 : ∀ z : ℝ, (gaussBonnet 0 0).derivative.eval z = 1 := fun z => by rw [gaussBonnet_eval₁]; ring
  have d1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 * (1 / r ^ 3)) 1 1 := by
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 * (1 / r ^ 3)) _ 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).fun_mul ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div (hasDerivAt_pow 3 (1 : ℝ)) (by norm_num))).const_sub 1
    exact h1.congr_deriv (by norm_num)
  refine
    { two_le := le_rfl
      rh_pos := one_pos
      smooth := fun r hr => contDiffAt_const.div (contDiffAt_id.pow 3) (pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le one_pos hr)))
      eqn := fun r _ => Eventually.of_forall fun s => by rw [gaussBonnet_eval]; ring
      W'_pos := fun r _ => by rw [e1]; exact one_pos
      lim := (tendsto_pow_atTop three_ne_zero).const_div_atTop 1
      ψinf_nonpos := le_rfl
      W'_inf := by rw [e1]; exact one_pos
      f_hor := by norm_num
      f'_hor := by rw [d1.deriv]; exact one_pos
      f_pos := ?_
      no_ghost := ?_ }
  · intro r hr
    have h0 : 0 < r := one_pos.trans hr
    have h1 : 1 - r ^ 2 * (1 / r ^ 3) = (r - 1) / r := by field_simp
    rw [h1]
    exact div_pos (by linarith) h0
  · intro r _
    have h1 : (fun r : ℝ => r ^ (2 - 1) * (gaussBonnet 0 0).derivative.eval (1 / r ^ 3)) = fun r => r := by funext r; rw [e1]; simp
    rw [h1, deriv_id'']
    exact one_pos

/-- So the main theorem applies, for example, to the Schwarzschild hole and the harmonic with `l = 2`, `γ = 6`. -/
theorem schwarzschild_exterior : Exterior (lovelockData 2 1 1 6 (gaussBonnet 0 0) fun r => 1 / r ^ 3) 1 (-2 * 0) :=
  schwarzschild.exterior (by norm_num) (by norm_num)

end Lovelock
