import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The energy argument

Radial equations of the form `(p u')' = (Q + σ² w) u` with `p > 0`, `w > 0` on an interval and a complex number `σ`, `Re σ > 0`.
If there is a real function `B` with `Q + B' - B² / p ≥ 0`, and if the current `ū (p u' + B u)` tends to zero at both ends, then `u = 0`.
With `p = f`, `w = 1 / f`, `Q = V / f`, `B = S` this is the method of the `S`-deformation.
No integral has to converge: the real and the imaginary part of the current are monotone.
-/

open Set Filter
open scoped Topology ComplexConjugate

namespace Lovelock

/-- `F` is monotone on a convex set `I` and tends to `0` at both ends (along `l₁` to the left and `l₂` to the right). Then `F = 0`. -/
theorem eq_zero_of_deriv_nonneg {I : Set ℝ} (hI : Convex ℝ I) (hO : IsOpen I) {l₁ l₂ : Filter ℝ} [l₁.NeBot] [l₂.NeBot]
    (h₁ : ∀ r ∈ I, ∀ᶠ s in l₁, s ∈ I ∧ s ≤ r) (h₂ : ∀ r ∈ I, ∀ᶠ s in l₂, s ∈ I ∧ r ≤ s)
    {F F' : ℝ → ℝ} (hd : ∀ r ∈ I, HasDerivAt F (F' r) r) (hp : ∀ r ∈ I, 0 ≤ F' r)
    (t₁ : Tendsto F l₁ (𝓝 0)) (t₂ : Tendsto F l₂ (𝓝 0)) : ∀ r ∈ I, F r = 0 := by
  have hm : MonotoneOn F I := by
    refine monotoneOn_of_deriv_nonneg hI (fun r hr => (hd r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [hO.interior_eq]; exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [hO.interior_eq]; intro r hr; rw [(hd r hr).deriv]; exact hp r hr
  intro r hr
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto t₂ ((h₂ r hr).mono fun s hs => hm hr hs.1 hs.2)
  · exact le_of_tendsto t₁ ((h₁ r hr).mono fun s hs => hm hs.1 hr hs.2)

/-- `u`, with derivative `u'`, solves `(p u')' = (Q + σ² w) u` on the set `I`. -/
structure RadialSolution (I : Set ℝ) (p Q w : ℝ → ℝ) (σ : ℂ) (u u' : ℝ → ℂ) : Prop where
  du : ∀ r ∈ I, HasDerivAt u (u' r) r
  eq : ∀ r ∈ I, HasDerivAt (fun s => (p s : ℂ) * u' s) (((Q r : ℂ) + σ ^ 2 * (w r : ℂ)) * u r) r

/-- The current `ū (p u' + B u)`. Its limits at the two ends of the interval are the boundary terms of the energy argument. -/
noncomputable def current (p B : ℝ → ℝ) (u u' : ℝ → ℂ) (r : ℝ) : ℂ := conj (u r) * ((p r : ℂ) * u' r + (B r : ℂ) * u r)

variable {I : Set ℝ} {p Q w B B' : ℝ → ℝ} {σ : ℂ} {u u' : ℝ → ℂ}

/-- The derivative of the current: `p |u' + (B/p) u|² + (Q + B' - B²/p) |u|² + σ² w |u|²`. This is (17) of the paper in a general form. -/
theorem RadialSolution.hasDerivAt_current (hu : RadialSolution I p Q w σ u u') {r : ℝ} (hr : r ∈ I) (hp : p r ≠ 0)
    (hB : HasDerivAt B (B' r) r) :
    HasDerivAt (current p B u u') (((p r * ‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2 + (Q r + B' r - B r ^ 2 / p r) * ‖u r‖ ^ 2 : ℝ) : ℂ)
      + σ ^ 2 * ((w r * ‖u r‖ ^ 2 : ℝ) : ℂ)) r := by
  have h1 : HasDerivAt (fun s => conj (u s)) (conj (u' r)) r := (hu.du r hr).star
  have h2 := h1.mul ((hu.eq r hr).add (hB.ofReal_comp.mul (hu.du r hr)))
  refine HasDerivAt.congr_deriv (f := current p B u u') h2 ?_
  have hpc : (p r : ℂ) ≠ 0 := by exact_mod_cast hp
  have n1 : ((‖u r‖ ^ 2 : ℝ) : ℂ) = u r * conj (u r) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have n2 : ((‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2 : ℝ) : ℂ)
      = (u' r + ((B r / p r : ℝ) : ℂ) * u r) * (conj (u' r) + ((B r / p r : ℝ) : ℂ) * conj (u r)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_add, map_mul, Complex.conj_ofReal]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, n1, n2]
  push_cast
  simp only [Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

/-- **The energy argument.** Let `p, w > 0` on an open interval `I` and `(p u')' = (Q + σ² w) u` there with `Re σ > 0`. If `Q + B' - B²/p ≥ 0` for
some differentiable real function `B` and the current `ū (p u' + B u)` tends to zero at both ends, then `u` vanishes on `I`. -/
theorem RadialSolution.eq_zero (hI : Convex ℝ I) (hO : IsOpen I) {l₁ l₂ : Filter ℝ} [l₁.NeBot] [l₂.NeBot]
    (h₁ : ∀ r ∈ I, ∀ᶠ s in l₁, s ∈ I ∧ s ≤ r) (h₂ : ∀ r ∈ I, ∀ᶠ s in l₂, s ∈ I ∧ r ≤ s)
    (hu : RadialSolution I p Q w σ u u') (hp : ∀ r ∈ I, 0 < p r) (hw : ∀ r ∈ I, 0 < w r)
    (hB : ∀ r ∈ I, HasDerivAt B (B' r) r) (hQ : ∀ r ∈ I, 0 ≤ Q r + B' r - B r ^ 2 / p r) (hσ : 0 < σ.re)
    (t₁ : Tendsto (current p B u u') l₁ (𝓝 0)) (t₂ : Tendsto (current p B u u') l₂ (𝓝 0)) : ∀ r ∈ I, u r = 0 := by
  have hd := fun r (hr : r ∈ I) => hu.hasDerivAt_current hr (hp r hr).ne' (hB r hr)
  have key : ∀ r ∈ I, w r * ‖u r‖ ^ 2 = 0 → u r = 0 := by
    intro r hr h
    have h3 : ‖u r‖ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (hw r hr).ne'
    simpa using h3
  have dre : ∀ r ∈ I, HasDerivAt (fun s => (current p B u u' s).re) (p r * ‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2
      + (Q r + B' r - B r ^ 2 / p r) * ‖u r‖ ^ 2 + (σ ^ 2).re * (w r * ‖u r‖ ^ 2)) r := by
    intro r hr
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hd r hr)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]
  have dim : ∀ r ∈ I, HasDerivAt (fun s => (current p B u u' s).im) ((σ ^ 2).im * (w r * ‖u r‖ ^ 2)) r := by
    intro r hr
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hd r hr)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal, zero_add]
  have re0 : Tendsto (fun z : ℂ => z.re) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
  have im0 : Tendsto (fun z : ℂ => z.im) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_im.tendsto 0
  have e1 : (σ ^ 2).im = 2 * σ.re * σ.im := by rw [pow_two, Complex.mul_im]; ring
  have e2 : (σ ^ 2).re = σ.re ^ 2 - σ.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
  have nn : ∀ r ∈ I, 0 ≤ w r * ‖u r‖ ^ 2 := fun r hr => mul_nonneg (hw r hr).le (sq_nonneg _)
  have zero_of : ∀ F F' : ℝ → ℝ, (∀ r ∈ I, F r = 0) → (∀ r ∈ I, HasDerivAt F (F' r) r) → ∀ r ∈ I, F' r = 0 := by
    intro F F' h0 hF r hr
    have : HasDerivAt F 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hr) fun s hs => h0 s hs)
    exact (hF r hr).unique this
  rcases lt_trichotomy σ.im 0 with him | him | him
  · -- the imaginary part of the current decreases
    have hneg : (σ ^ 2).im < 0 := by rw [e1]; nlinarith
    have h0 := eq_zero_of_deriv_nonneg hI hO h₁ h₂ (F := fun s => -(current p B u u' s).im) (fun r hr => (dim r hr).fun_neg)
      (fun r hr => by have := nn r hr; nlinarith) (by simpa using (im0.comp t₁).neg) (by simpa using (im0.comp t₂).neg)
    intro r hr
    have h := zero_of _ _ h0 (fun r hr => (dim r hr).fun_neg) r hr
    exact key r hr ((mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hneg.ne)
  · -- `σ` is real and positive
    have hpos : 0 < (σ ^ 2).re := by rw [e2, him]; have := pow_pos hσ 2; linarith
    have hnn : ∀ r ∈ I, 0 ≤ p r * ‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2 + (Q r + B' r - B r ^ 2 / p r) * ‖u r‖ ^ 2 := fun r hr =>
      add_nonneg (mul_nonneg (hp r hr).le (sq_nonneg _)) (mul_nonneg (hQ r hr) (sq_nonneg _))
    have h0 := eq_zero_of_deriv_nonneg hI hO h₁ h₂ dre (fun r hr => add_nonneg (hnn r hr) (mul_nonneg hpos.le (nn r hr)))
      (re0.comp t₁) (re0.comp t₂)
    intro r hr
    have h := zero_of _ _ h0 dre r hr
    have h1 := hnn r hr
    have h2 := mul_nonneg hpos.le (nn r hr)
    have h3 : (σ ^ 2).re * (w r * ‖u r‖ ^ 2) = 0 := by linarith
    exact key r hr ((mul_eq_zero.mp h3).resolve_left hpos.ne')
  · -- the imaginary part of the current increases
    have hpos : 0 < (σ ^ 2).im := by rw [e1]; positivity
    have h0 := eq_zero_of_deriv_nonneg hI hO h₁ h₂ dim (fun r hr => mul_nonneg hpos.le (nn r hr)) (im0.comp t₁) (im0.comp t₂)
    intro r hr
    exact key r hr ((mul_eq_zero.mp (zero_of _ _ h0 dim r hr)).resolve_left hpos.ne')

/-- The energy argument on a half line `(a, ∞)`. -/
theorem RadialSolution.eq_zero_Ioi {a : ℝ} (hu : RadialSolution (Ioi a) p Q w σ u u') (hp : ∀ r, a < r → 0 < p r) (hw : ∀ r, a < r → 0 < w r)
    (hB : ∀ r, a < r → HasDerivAt B (B' r) r) (hQ : ∀ r, a < r → 0 ≤ Q r + B' r - B r ^ 2 / p r) (hσ : 0 < σ.re)
    (t₁ : Tendsto (current p B u u') (𝓝[>] a) (𝓝 0)) (t₂ : Tendsto (current p B u u') atTop (𝓝 0)) : ∀ r, a < r → u r = 0 := by
  refine hu.eq_zero (convex_Ioi a) isOpen_Ioi (l₁ := 𝓝[>] a) (l₂ := atTop) ?_ ?_ hp hw hB hQ hσ t₁ t₂
  · intro r hr
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs using ⟨hs.1, hs.2.le⟩
  · intro r hr
    filter_upwards [eventually_ge_atTop r] with s hs using ⟨lt_of_lt_of_le hr hs, hs⟩

/-- The energy argument on a finite interval `(a, b)`. -/
theorem RadialSolution.eq_zero_Ioo {a b : ℝ} (hu : RadialSolution (Ioo a b) p Q w σ u u') (hp : ∀ r ∈ Ioo a b, 0 < p r)
    (hw : ∀ r ∈ Ioo a b, 0 < w r) (hB : ∀ r ∈ Ioo a b, HasDerivAt B (B' r) r) (hQ : ∀ r ∈ Ioo a b, 0 ≤ Q r + B' r - B r ^ 2 / p r) (hσ : 0 < σ.re)
    (t₁ : Tendsto (current p B u u') (𝓝[>] a) (𝓝 0)) (t₂ : Tendsto (current p B u u') (𝓝[<] b) (𝓝 0)) : ∀ r ∈ Ioo a b, u r = 0 := by
  have : (𝓝[>] a).NeBot := nhdsGT_neBot a
  have : (𝓝[<] b).NeBot := nhdsLT_neBot b
  refine hu.eq_zero (convex_Ioo a b) isOpen_Ioo (l₁ := 𝓝[>] a) (l₂ := 𝓝[<] b) ?_ ?_ hp hw hB hQ hσ t₁ t₂
  · intro r hr
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs using ⟨⟨hs.1, hs.2.trans hr.2⟩, hs.2.le⟩
  · intro r hr
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs using ⟨⟨hr.1.trans hs.1, hs.2⟩, hs.1.le⟩

/-- **The integral identity** on `[a, b]`: the integral of `p |u' + (B/p) u|² + (Q + B' - B²/p) |u|²` plus `σ²` times the integral of `w |u|²` is the
difference of the boundary terms `ū (p u' + B u)`. With zero boundary terms this is `E[u] = -σ² ‖u‖²`, equation (16) of the paper, on a finite interval. -/
theorem RadialSolution.integral_identity {a b : ℝ} (hab : a ≤ b) (hu : RadialSolution (Icc a b) p Q w σ u u') (hp : ∀ r ∈ Icc a b, p r ≠ 0)
    (hB : ∀ r ∈ Icc a b, HasDerivAt B (B' r) r)
    (c₁ : ContinuousOn p (Icc a b)) (c₂ : ContinuousOn Q (Icc a b)) (c₃ : ContinuousOn w (Icc a b)) (c₄ : ContinuousOn B' (Icc a b))
    (c₅ : ContinuousOn u' (Icc a b)) :
    ((∫ r in a..b, (p r * ‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2 + (Q r + B' r - B r ^ 2 / p r) * ‖u r‖ ^ 2) : ℝ) : ℂ)
      + σ ^ 2 * ((∫ r in a..b, w r * ‖u r‖ ^ 2 : ℝ) : ℂ) = current p B u u' b - current p B u u' a := by
  have cu : ContinuousOn u (Icc a b) := fun r hr => (hu.du r hr).continuousAt.continuousWithinAt
  have cB : ContinuousOn B (Icc a b) := fun r hr => (hB r hr).continuousAt.continuousWithinAt
  have cBp : ContinuousOn (fun r => ((B r / p r : ℝ) : ℂ)) (Icc a b) := Complex.continuous_ofReal.comp_continuousOn (cB.div c₁ hp)
  have k1 : ContinuousOn (fun r => p r * ‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2 + (Q r + B' r - B r ^ 2 / p r) * ‖u r‖ ^ 2) (Icc a b) :=
    (c₁.mul ((c₅.add (cBp.mul cu)).norm.pow 2)).add (((c₂.add c₄).sub ((cB.pow 2).div c₁ hp)).mul (cu.norm.pow 2))
  have k2 : ContinuousOn (fun r => w r * ‖u r‖ ^ 2) (Icc a b) := c₃.mul (cu.norm.pow 2)
  rw [← uIcc_of_le hab] at k1 k2
  have i1 : IntervalIntegrable (fun r => ((p r * ‖u' r + ((B r / p r : ℝ) : ℂ) * u r‖ ^ 2 + (Q r + B' r - B r ^ 2 / p r) * ‖u r‖ ^ 2 : ℝ) : ℂ))
      MeasureTheory.volume a b := (Complex.continuous_ofReal.comp_continuousOn k1).intervalIntegrable
  have i2 : IntervalIntegrable (fun r => σ ^ 2 * ((w r * ‖u r‖ ^ 2 : ℝ) : ℂ)) MeasureTheory.volume a b :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn k2)).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hu.hasDerivAt_current (by rwa [uIcc_of_le hab] at hr)
    (hp r (by rwa [uIcc_of_le hab] at hr)) (hB r (by rwa [uIcc_of_le hab] at hr))) (i1.add i2), intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

end Lovelock
