import LLEnergy
import LLPositivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 1(a): no growing solution of the scalar master equation

The master equation is `-d²Ψ/dr*² + V Ψ = -σ² Ψ` with `dr* = dr/f`, that is `f (f Ψ')' = (V + σ²) Ψ`.
It is taken from Takahashi and Soda; its derivation from the linearised field equations is not formalised here.
-/

open Set Filter
open scoped Topology ComplexConjugate

namespace Lovelock

theorem tendsto_ofReal_zero {l : Filter ℝ} {F : ℝ → ℝ} (hF : Tendsto F l (𝓝 0)) : Tendsto (fun r => (F r : ℂ)) l (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp hF
  rwa [Complex.ofReal_zero] at h

/-- `Ψ`, with derivative `Ψ'`, solves the scalar master equation `f (f Ψ')' = (V + σ²) Ψ` for `r > rh`; `σ` is the growth rate in `e^{σt}`. -/
structure MasterSolution (D : Data) (rh : ℝ) (σ : ℂ) (Ψ Ψ' : ℝ → ℂ) : Prop where
  dΨ : ∀ r, rh < r → HasDerivAt Ψ (Ψ' r) r
  eq : ∀ r, rh < r → HasDerivAt (fun s => (D.f s : ℂ) * Ψ' s) (((D.V r : ℂ) + σ ^ 2) / (D.f r : ℂ) * Ψ r) r

/-- The boundary conditions of a growing mode, in terms of `u = hΨ`. At the horizon `Ψ → 0` and `f Ψ' = dΨ/dr* → 0`. At infinity `u` is bounded
and `(f Ψ' + S₀ Ψ)/h → 0`; this quantity is `f r² g u'` of the paper (`flux_eq` below), so the second condition is (12) of the paper. -/
structure BoundaryConditions (D : Data) (rh : ℝ) (Ψ Ψ' : ℝ → ℂ) : Prop where
  hor : Tendsto Ψ (𝓝[>] rh) (𝓝 0)
  hor' : Tendsto (fun r => (D.f r : ℂ) * Ψ' r) (𝓝[>] rh) (𝓝 0)
  inf : ∃ C : ℝ, ∀ᶠ r in atTop, ‖(D.h r : ℂ) * Ψ r‖ ≤ C
  inf' : Tendsto (fun r => ((D.f r : ℂ) * Ψ' r + (D.S₀ r : ℂ) * Ψ r) / (D.h r : ℂ)) atTop (𝓝 0)

variable {D : Data} {rh L : ℝ} {σ : ℂ} {Ψ Ψ' : ℝ → ℂ}

theorem MasterSolution.toRadial (h : Exterior D rh L) (hΨ : MasterSolution D rh σ Ψ Ψ') :
    RadialSolution (Ioi rh) D.f (fun r => D.V r / D.f r) (fun r => 1 / D.f r) σ Ψ Ψ' where
  du := fun r hr => hΨ.dΨ r hr
  eq := by
    intro r hr
    have h0 : (D.f r : ℂ) ≠ 0 := by exact_mod_cast (h.f_pos r hr).ne'
    refine (hΨ.eq r hr).congr_deriv ?_
    push_cast
    field_simp

/-- The `S`-deformation for a master equation: if `V + f B' - B² ≥ 0` for a differentiable function `B` and the boundary terms `Ψ̄ (f Ψ' + B Ψ)`
vanish at both ends, there is no solution with `Re σ > 0` except zero. -/
theorem MasterSolution.eq_zero_of_deformation (h : Exterior D rh L) (hΨ : MasterSolution D rh σ Ψ Ψ') (hσ : 0 < σ.re) {B : ℝ → ℝ}
    (hB : ∀ r, rh < r → DifferentiableAt ℝ B r) (hV : ∀ r, rh < r → 0 ≤ D.V r + D.f r * deriv B r - B r ^ 2)
    (t₁ : Tendsto (current D.f B Ψ Ψ') (𝓝[>] rh) (𝓝 0)) (t₂ : Tendsto (current D.f B Ψ Ψ') atTop (𝓝 0)) : ∀ r, rh < r → Ψ r = 0 := by
  refine (hΨ.toRadial h).eq_zero_Ioi (B' := deriv B) h.f_pos (fun r hr => one_div_pos.mpr (h.f_pos r hr)) (fun r hr => (hB r hr).hasDerivAt) ?_ hσ t₁ t₂
  intro r hr
  have h0 := h.f_pos r hr
  have e : D.V r / D.f r + deriv B r - B r ^ 2 / D.f r = (D.V r + D.f r * deriv B r - B r ^ 2) / D.f r := by field_simp
  rw [e]
  exact div_nonneg (hV r hr) h0.le

theorem BoundaryConditions.current_hor (hb : BoundaryConditions D rh Ψ Ψ') {B : ℝ → ℝ} (hB : ContinuousAt B rh) :
    Tendsto (current D.f B Ψ Ψ') (𝓝[>] rh) (𝓝 0) := by
  have h1 : Tendsto (fun r => conj (Ψ r)) (𝓝[>] rh) (𝓝 0) := by
    have h := (Complex.continuous_conj.tendsto 0).comp hb.hor
    rwa [map_zero] at h
  have h2 : Tendsto (fun r => (B r : ℂ)) (𝓝[>] rh) (𝓝 (B rh : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hB.tendsto.mono_left nhdsWithin_le_nhds)
  have h3 := h1.mul (hb.hor'.add (h2.mul hb.hor))
  rw [zero_mul] at h3
  exact h3

/-- The boundary term at infinity for `S₀`: a bounded function times a function that tends to zero. -/
theorem BoundaryConditions.current_inf₀ (h : Exterior D rh L) (hb : BoundaryConditions D rh Ψ Ψ') :
    Tendsto (current D.f D.S₀ Ψ Ψ') atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb.inf
  have h1 : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun r => conj ((D.h r : ℂ) * Ψ r)) :=
    ⟨C, by
      rw [eventually_map]
      filter_upwards [hC] with r hr
      simpa using hr⟩
  refine (isBoundedUnder_le_mul_tendsto_zero h1 hb.inf').congr' ?_
  filter_upwards [eventually_ge_atTop rh] with r hr
  have h2 : (D.h r : ℂ) ≠ 0 := by exact_mod_cast (h.reg r hr).h_ne_zero (h.H_pos hr).ne'
  rw [current, map_mul, Complex.conj_ofReal]
  field_simp

/-- The additional boundary term at infinity for `S`, for `μ > 0`: `(S - S₀)|Ψ|² = (γ/n)(1 - q)(rT'/T²)|u|²/H²` tends to zero. -/
theorem BoundaryConditions.current_inf (h : Exterior D rh L) (hμ : 0 < D.μ) (hb : BoundaryConditions D rh Ψ Ψ') :
    Tendsto (current D.f D.S Ψ Ψ') atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb.inf
  have hm : 0 < D.γ - D.n * D.K := by have := h.nK_lt; linarith
  have h3 : Tendsto (fun r => D.γ / (D.n * r) * (1 - D.q r) * ‖Ψ r‖ ^ 2) atTop (𝓝 0) := by
    have hl : Tendsto (fun r => D.γ / D.n / (D.γ - D.n * D.K) ^ 2 * C ^ 2 * (r * deriv D.T r / D.T r ^ 2)) atTop (𝓝 0) := by
      simpa using h.lim_T.const_mul (D.γ / D.n / (D.γ - D.n * D.K) ^ 2 * C ^ 2)
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [eventually_ge_atTop rh] with r hr
      have h4 := (h.reg r hr).pos
      have h5 := h.n_pos
      have h6 := h.γ_pos
      have h7 : 0 ≤ 1 - D.q r := by have := (h.q_mem hμ hr).2; linarith
      positivity
    · filter_upwards [eventually_ge_atTop rh, hC] with r hr hCr
      have hR := h.reg r hr
      have h4 := hR.pos
      have h5 := h.n_pos
      have h6 := h.γ_pos
      have h7 := h.q_mem hμ hr
      have h8 := h.m_le_H hμ.le hr
      have h9 := h.H_pos hr
      have hT := hR.T_pos
      have hT' := hR.T'_pos
      have hw : √(deriv D.T r) ^ 2 = deriv D.T r := Real.sq_sqrt hT'.le
      have hh : 0 < D.h r ^ 2 := pow_pos (div_pos (mul_pos h9 hT) (mul_pos h4 (Real.sqrt_pos.mpr hT'))) 2
      have hu : ‖Ψ r‖ ^ 2 * D.h r ^ 2 ≤ C ^ 2 := by
        have h10 : ‖(D.h r : ℂ) * Ψ r‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCr 2
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h10
        linarith
      have h11 : ‖Ψ r‖ ^ 2 ≤ C ^ 2 / D.h r ^ 2 := (le_div_iff₀ hh).mpr hu
      have h12 : C ^ 2 / D.h r ^ 2 = C ^ 2 * (r ^ 2 * deriv D.T r / D.T r ^ 2) / D.H r ^ 2 := by
        rw [Data.h, div_pow, mul_pow, mul_pow, hw]; field_simp
      have h13 : C ^ 2 * (r ^ 2 * deriv D.T r / D.T r ^ 2) / D.H r ^ 2
          ≤ C ^ 2 * (r ^ 2 * deriv D.T r / D.T r ^ 2) / (D.γ - D.n * D.K) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hm 2) (pow_le_pow_left₀ hm.le h8 2)
      calc D.γ / (D.n * r) * (1 - D.q r) * ‖Ψ r‖ ^ 2
          ≤ D.γ / (D.n * r) * 1 * (C ^ 2 * (r ^ 2 * deriv D.T r / D.T r ^ 2) / (D.γ - D.n * D.K) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [h7.1]) (by positivity)) (h11.trans (h12.trans_le h13)) (sq_nonneg _)
              (by positivity)
        _ = D.γ / D.n / (D.γ - D.n * D.K) ^ 2 * C ^ 2 * (r * deriv D.T r / D.T r ^ 2) := by field_simp
  have h4 : Tendsto (fun r => ((D.γ / (D.n * r) * (1 - D.q r) * ‖Ψ r‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := tendsto_ofReal_zero h3
  have h5 := (hb.current_inf₀ h).add h4
  rw [add_zero] at h5
  refine h5.congr fun r => ?_
  have h6 : ((‖Ψ r‖ ^ 2 : ℝ) : ℂ) = Ψ r * conj (Ψ r) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h7 : D.S r = D.S₀ r + D.γ / (D.n * r) * (1 - D.q r) := rfl
  rw [current, current, h7, Complex.ofReal_mul (D.γ / (D.n * r) * (1 - D.q r)), h6]
  push_cast
  ring

/-- **Theorem 1(a) for the master equation.** Outside the horizon let (H1), (H2) hold in the form `Exterior` and let `2T'² - TT'' ≥ 0`. Then a solution
of the scalar master equation with `Re σ > 0` and the boundary conditions `BoundaryConditions` is zero. Both signs of `μ` are allowed. -/
theorem no_growing_scalar_mode (h : Exterior D rh L) (hT : ∀ r, rh < r → 0 ≤ 2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r)
    (hΨ : MasterSolution D rh σ Ψ Ψ') (hb : BoundaryConditions D rh Ψ Ψ') (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 := by
  rcases le_or_gt D.μ 0 with hμ | hμ
  · have hd : ∀ r, rh ≤ r → DifferentiableAt ℝ D.S₀ r := fun r hr => (h.reg r hr).differentiableAt_S₀ (h.H_pos hr).ne'
    exact hΨ.eq_zero_of_deformation h hσ (fun r hr => hd r hr.le) (fun r hr => h.deformed₀_nonneg hμ hr.le (hT r hr))
      (hb.current_hor (hd rh le_rfl).continuousAt) (hb.current_inf₀ h)
  · have hd : ∀ r, rh ≤ r → DifferentiableAt ℝ D.S r := fun r hr =>
      (h.reg r hr).differentiableAt_S h.n_pos.ne' (h.H_pos hr).ne' (h.den_pos hμ hr).ne'
    exact hΨ.eq_zero_of_deformation h hσ (fun r hr => hd r hr.le) (fun r hr => h.deformed_nonneg hμ hr.le (hT r hr))
      (hb.current_hor (hd rh le_rfl).continuousAt) (hb.current_inf h hμ)

/-- The same with the hypothesis in the words of the paper: `1/T` is a convex function on `(rh, ∞)`. -/
theorem no_growing_scalar_mode_of_convex (h : Exterior D rh L) (hT : ConvexOn ℝ (Ioi rh) fun r => 1 / D.T r)
    (hΨ : MasterSolution D rh σ Ψ Ψ') (hb : BoundaryConditions D rh Ψ Ψ') (hσ : 0 < σ.re) : ∀ r, rh < r → Ψ r = 0 :=
  no_growing_scalar_mode h ((convexOn_one_div_iff fun r hr => h.reg r (le_of_lt hr)).mp hT) hΨ hb hσ

/-- `f r² g u'` of the paper, with `u = hΨ` and `g = T'/(HT)²`, is `(f Ψ' + S₀ Ψ)/h`. So the last boundary condition is (12) of the paper. -/
theorem flux_eq {r : ℝ} (hD : D.Reg r) (hH : D.H r ≠ 0) (hΨ : HasDerivAt Ψ (Ψ' r) r) :
    ((D.f r * r ^ 2 * (deriv D.T r / (D.H r * D.T r) ^ 2) : ℝ) : ℂ) * deriv (fun s => (D.h s : ℂ) * Ψ s) r
      = ((D.f r : ℂ) * Ψ' r + (D.S₀ r : ℂ) * Ψ r) / (D.h r : ℂ) := by
  have h1 : HasDerivAt (fun s => (D.h s : ℂ) * Ψ s) _ r := (hD.hasDerivAt_h hH).ofReal_comp.mul hΨ
  have h2 := hD.h_ne_zero hH
  have h3 : (D.h r : ℂ) ≠ 0 := by exact_mod_cast h2
  have h4 : r ^ 2 * (deriv D.T r / (D.H r * D.T r) ^ 2) = 1 / D.h r ^ 2 := by
    have hw : √(deriv D.T r) ^ 2 = deriv D.T r := Real.sq_sqrt hD.T'_pos.le
    have h5 := hD.T_pos.ne'
    have h6 := hD.pos.ne'
    have h7 := hD.T'_pos.ne'
    rw [Data.h, div_pow, mul_pow r, hw]; field_simp
  rw [h1.deriv, mul_assoc (D.f r), h4, Data.S₀, hD.deriv_h_div hH]
  obtain ⟨l, hl⟩ : ∃ l, l = deriv D.H r / D.H r + deriv D.T r / D.T r - 1 / r - deriv (deriv D.T) r / (2 * deriv D.T r) := ⟨_, rfl⟩
  rw [← hl]
  push_cast
  field_simp
  ring

/-- The function `g = T'/(HT)²` of the paper, equation (7). -/
noncomputable def Data.g (D : Data) (r : ℝ) : ℝ := deriv D.T r / (D.H r * D.T r) ^ 2

/-- `g'/g = T''/T' - 2H'/H - 2T'/T`; this is (10) of the paper. -/
theorem Data.Reg.hasDerivAt_g {r : ℝ} (hD : D.Reg r) (hH : D.H r ≠ 0) :
    HasDerivAt D.g (D.g r * (deriv (deriv D.T) r / deriv D.T r - 2 * (deriv D.H r / D.H r) - 2 * (deriv D.T r / D.T r))) r := by
  have h1 := hD.T_pos.ne'
  have h2 := hD.T'_pos.ne'
  refine HasDerivAt.congr_deriv (f := D.g) (hD.hasDerivAt_T'.div ((hD.hasDerivAt_H.differentiableAt.hasDerivAt.mul hD.hasDerivAt_T).fun_pow 2)
    (pow_ne_zero 2 (mul_ne_zero hH h1))) ?_
  simp only [Pi.mul_apply, Data.g]
  push_cast
  field_simp
  ring

/-- **The master equation in a simple form**, equation (8) of the paper: `u = hΨ` satisfies `(f r² g u')' = -(γ/n) r g' u + σ² (r² g/f) u`. -/
theorem MasterSolution.simple_form (h : Exterior D rh L) (hΨ : MasterSolution D rh σ Ψ Ψ') {r : ℝ} (hr : rh < r) :
    HasDerivAt (fun s => ((D.f s * s ^ 2 * D.g s : ℝ) : ℂ) * deriv (fun s => (D.h s : ℂ) * Ψ s) s)
      (((-(D.γ / D.n * r * deriv D.g r) : ℝ) + σ ^ 2 * ((r ^ 2 * D.g r / D.f r : ℝ) : ℂ)) * ((D.h r : ℂ) * Ψ r)) r := by
  have hR := h.reg r hr.le
  have hH := (h.H_pos hr.le).ne'
  have hh := hR.h_ne_zero hH
  have hhc : (D.h r : ℂ) ≠ 0 := by exact_mod_cast hh
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hR.pos.ne'
  have hf0 : (D.f r : ℂ) ≠ 0 := by exact_mod_cast (h.f_pos r hr).ne'
  have hn0 : (D.n : ℂ) ≠ 0 := by exact_mod_cast h.n_pos.ne'
  have e : (fun s => ((D.f s * s ^ 2 * D.g s : ℝ) : ℂ) * deriv (fun s => (D.h s : ℂ) * Ψ s) s)
      =ᶠ[𝓝 r] fun s => ((D.f s : ℂ) * Ψ' s + (D.S₀ s : ℂ) * Ψ s) / (D.h s : ℂ) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact flux_eq (h.reg s hs.le) (h.H_pos hs.le).ne' (hΨ.dΨ s hs)
  have d1 : HasDerivAt (fun s => (D.f s : ℂ) * Ψ' s + (D.S₀ s : ℂ) * Ψ s) _ r :=
    (hΨ.eq r hr).add ((hR.differentiableAt_S₀ hH).hasDerivAt.ofReal_comp.mul (hΨ.dΨ r hr))
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (d1.div (hR.hasDerivAt_h hH).ofReal_comp hhc) e) ?_
  have hg : D.g r = 1 / (r ^ 2 * D.h r ^ 2) := by
    have hw : √(deriv D.T r) ^ 2 = deriv D.T r := Real.sq_sqrt hR.T'_pos.le
    have h5 := hR.T_pos.ne'
    have h6 := hR.pos.ne'
    have h7 := hR.T'_pos.ne'
    rw [Data.h, div_pow, mul_pow r, hw, Data.g]; field_simp
  obtain ⟨l, hl⟩ : ∃ l, l = deriv D.H r / D.H r + deriv D.T r / D.T r - 1 / r - deriv (deriv D.T) r / (2 * deriv D.T r) := ⟨_, rfl⟩
  have hg' : deriv D.g r = -(2 * (l + 1 / r)) / (r ^ 2 * D.h r ^ 2) := by
    have h7 := hR.T'_pos.ne'
    rw [(hR.hasDerivAt_g hH).deriv, hg, hl]; field_simp; ring
  have hS : D.S₀ r = D.f r * l := by rw [Data.S₀, hR.deriv_h_div hH, hl]
  have hV : D.V r = 2 * D.γ * D.f r / (D.n * r) * (l + 1 / r) - D.f r * deriv D.S₀ r + (D.f r * l) ^ 2 := by
    rw [Data.V, hR.deriv_mul_h_div hH, hS, hl]; ring
  rw [hg', hg, hV, hS, ← hl]
  push_cast
  field_simp
  ring

/-- The conditions at the horizon follow from regularity at the future horizon: if `Ψ = e^{σ r*} Φ` with `Re σ > 0`, `Φ` and `Φ'` bounded near `rh`,
`dr*/dr = 1/f` and `r* → -∞` at `rh`, then `Ψ → 0` and `f Ψ' → 0`. -/
theorem horizon_of_regular {f x : ℝ → ℝ} {Φ Φ' : ℝ → ℂ} {C : ℝ} (hf : ∀ r, rh < r → 0 < f r) (hf0 : Tendsto f (𝓝[>] rh) (𝓝 0))
    (hx : ∀ r, rh < r → HasDerivAt x (1 / f r) r) (hx0 : Tendsto x (𝓝[>] rh) atBot) (hσ : 0 < σ.re)
    (dΨ : ∀ r, rh < r → HasDerivAt Ψ (Ψ' r) r) (dΦ : ∀ r, rh < r → HasDerivAt Φ (Φ' r) r)
    (e : ∀ r, rh < r → Ψ r = Complex.exp (σ * x r) * Φ r) (b : ∀ᶠ r in 𝓝[>] rh, ‖Φ r‖ ≤ C) (b' : ∀ᶠ r in 𝓝[>] rh, ‖Φ' r‖ ≤ C) :
    Tendsto Ψ (𝓝[>] rh) (𝓝 0) ∧ Tendsto (fun r => (f r : ℂ) * Ψ' r) (𝓝[>] rh) (𝓝 0) := by
  have h0 : Tendsto (fun r => Complex.exp (σ * x r)) (𝓝[>] rh) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun r => Real.exp (σ.re * x r)) (𝓝[>] rh) (𝓝 0) := Real.tendsto_exp_atBot.comp (hx0.const_mul_atBot hσ)
    refine h1.congr fun r => ?_
    rw [Complex.norm_exp, Complex.re_mul_ofReal]
  have bb : ∀ {F : ℝ → ℂ}, (∀ᶠ r in 𝓝[>] rh, ‖F r‖ ≤ C) → IsBoundedUnder (· ≤ ·) (𝓝[>] rh) (norm ∘ F) := fun h => ⟨C, by rwa [eventually_map]⟩
  have t1 := h0.zero_mul_isBoundedUnder_le (bb b)
  have t2 := h0.zero_mul_isBoundedUnder_le (bb b')
  have t3 : Tendsto (fun r => (f r : ℂ)) (𝓝[>] rh) (𝓝 0) := tendsto_ofReal_zero hf0
  constructor
  · refine t1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (e r hr).symm
  · have t4 := (t1.const_mul σ).add (t3.mul t2)
    simp only [mul_zero, add_zero] at t4
    refine t4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hfr : (f r : ℂ) ≠ 0 := by exact_mod_cast (hf r hr).ne'
    have h1 : HasDerivAt (fun s => Complex.exp (σ * x s) * Φ s) _ r := ((hx r hr).ofReal_comp.const_mul σ).cexp.mul (dΦ r hr)
    have h2 : Ψ =ᶠ[𝓝 r] fun s => Complex.exp (σ * x s) * Φ s := by
      filter_upwards [eventually_gt_nhds hr] with s hs using e s hs
    rw [(dΨ r hr).unique (h1.congr_of_eventuallyEq h2)]
    push_cast
    field_simp

end Lovelock
