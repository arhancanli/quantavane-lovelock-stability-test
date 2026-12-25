import LLLovelock

/-!
# Vector and tensor modes: the direction "no growing mode" of Theorem 1(c)

The two radial equations are those of Takahashi and Soda in the form used in the paper. They are taken as given; only the energy argument is proved.
-/

open Set Filter
open scoped Topology ComplexConjugate

namespace Lovelock

variable {D : Data} {rh κ c : ℝ} {σ : ℂ} {u u' : ℝ → ℂ}

theorem tendsto_conj_zero {l : Filter ℝ} (h : Tendsto u l (𝓝 0)) : Tendsto (fun r => conj (u r)) l (𝓝 0) := by
  have h1 := (Complex.continuous_conj.tendsto 0).comp h
  rwa [map_zero] at h1

theorem current_zero_eq (p : ℝ → ℝ) (u u' : ℝ → ℂ) (r : ℝ) : current p (fun _ => 0) u u' r = conj (u r) * ((p r : ℂ) * u' r) := by
  rw [current]; simp

/-- **Vector modes.** `ω` solves `(f/(r²T') ω')' = (κ/(r³T) + σ²/(r²T'f)) ω` for `r > rh` with `κ ≥ 0`. If `ω → 0`, `f ω' → 0` at the horizon, and `ω` is
bounded and `f ω'/(r²T') → 0` at infinity, then `Re σ > 0` is impossible unless `ω = 0`. No convexity is used. -/
theorem no_growing_vector_mode (hD : ∀ r, rh ≤ r → D.Reg r) (hf : ∀ r, rh < r → 0 < D.f r) (hκ : 0 ≤ κ) (hσ : 0 < σ.re)
    (du : ∀ r, rh < r → HasDerivAt u (u' r) r)
    (eq : ∀ r, rh < r → HasDerivAt (fun s => ((D.f s / (s ^ 2 * deriv D.T s) : ℝ) : ℂ) * u' s)
      ((((κ / (r ^ 3 * D.T r) : ℝ) : ℂ) + σ ^ 2 * ((1 / (r ^ 2 * deriv D.T r * D.f r) : ℝ) : ℂ)) * u r) r)
    (hor : Tendsto u (𝓝[>] rh) (𝓝 0)) (hor' : Tendsto (fun r => (D.f r : ℂ) * u' r) (𝓝[>] rh) (𝓝 0))
    (inf : ∃ C : ℝ, ∀ᶠ r in atTop, ‖u r‖ ≤ C)
    (inf' : Tendsto (fun r => ((D.f r / (r ^ 2 * deriv D.T r) : ℝ) : ℂ) * u' r) atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 := by
  have hs : RadialSolution (Ioi rh) (fun s => D.f s / (s ^ 2 * deriv D.T s)) (fun r => κ / (r ^ 3 * D.T r))
      (fun r => 1 / (r ^ 2 * deriv D.T r * D.f r)) σ u u' := ⟨fun r hr => du r hr, fun r hr => eq r hr⟩
  have pos : ∀ r, rh < r → 0 < r ^ 2 * deriv D.T r := fun r hr => mul_pos (pow_pos (hD r hr.le).pos 2) (hD r hr.le).T'_pos
  refine hs.eq_zero_Ioi (B := fun _ => 0) (B' := fun _ => 0) (fun r hr => div_pos (hf r hr) (pos r hr))
    (fun r hr => one_div_pos.mpr (mul_pos (pos r hr) (hf r hr))) (fun r _ => hasDerivAt_const r 0) ?_ hσ ?_ ?_
  · intro r hr
    have h1 := (hD r hr.le).pos
    have h2 := (hD r hr.le).T_pos
    have h3 : κ / (r ^ 3 * D.T r) + 0 - 0 ^ 2 / (D.f r / (r ^ 2 * deriv D.T r)) = κ / (r ^ 3 * D.T r) := by simp
    rw [h3]; positivity
  · have h0 := hD rh le_rfl
    have h1 : ContinuousAt (fun r => 1 / (r ^ 2 * deriv D.T r)) rh :=
      continuousAt_const.div ((continuousAt_id.pow 2).mul h0.hasDerivAt_T'.continuousAt) (mul_pos (pow_pos h0.pos 2) h0.T'_pos).ne'
    have h2 : Tendsto (fun r => ((1 / (r ^ 2 * deriv D.T r) : ℝ) : ℂ)) (𝓝[>] rh) (𝓝 ((1 / (rh ^ 2 * deriv D.T rh) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (h1.tendsto.mono_left nhdsWithin_le_nhds)
    have h3 := (tendsto_conj_zero hor).mul (h2.mul hor')
    rw [zero_mul] at h3
    refine h3.congr fun r => ?_
    rw [current_zero_eq]; push_cast; ring
  · obtain ⟨C, hC⟩ := inf
    have h1 : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun r => conj (u r)) :=
      ⟨C, by rw [eventually_map]; filter_upwards [hC] with r hr; simpa using hr⟩
    exact (isBoundedUnder_le_mul_tendsto_zero h1 inf').congr fun r => (current_zero_eq _ u u' r).symm

/-- **Tensor modes.** `χ` solves `(f r²T' χ')' = (c r T'' + σ² r²T'/f) χ` for `r > rh` with `c ≥ 0` (in the paper `c = (2K + γ_t)/(n-2)`), and `T'' ≥ 0`. If
`χ → 0`, `f χ' → 0` at the horizon, and `χ → 0` and `f r²T' χ'` is bounded at infinity, then `Re σ > 0` is impossible unless `χ = 0`. -/
theorem no_growing_tensor_mode (hD : ∀ r, rh ≤ r → D.Reg r) (hf : ∀ r, rh < r → 0 < D.f r) (hc : 0 ≤ c) (hσ : 0 < σ.re)
    (hT : ∀ r, rh < r → 0 ≤ deriv (deriv D.T) r) (du : ∀ r, rh < r → HasDerivAt u (u' r) r)
    (eq : ∀ r, rh < r → HasDerivAt (fun s => ((D.f s * (s ^ 2 * deriv D.T s) : ℝ) : ℂ) * u' s)
      ((((c * r * deriv (deriv D.T) r : ℝ) : ℂ) + σ ^ 2 * ((r ^ 2 * deriv D.T r / D.f r : ℝ) : ℂ)) * u r) r)
    (hor : Tendsto u (𝓝[>] rh) (𝓝 0)) (hor' : Tendsto (fun r => (D.f r : ℂ) * u' r) (𝓝[>] rh) (𝓝 0)) (inf : Tendsto u atTop (𝓝 0))
    (inf' : ∃ C : ℝ, ∀ᶠ r in atTop, ‖((D.f r * (r ^ 2 * deriv D.T r) : ℝ) : ℂ) * u' r‖ ≤ C) : ∀ r, rh < r → u r = 0 := by
  have hs : RadialSolution (Ioi rh) (fun s => D.f s * (s ^ 2 * deriv D.T s)) (fun r => c * r * deriv (deriv D.T) r)
      (fun r => r ^ 2 * deriv D.T r / D.f r) σ u u' := ⟨fun r hr => du r hr, fun r hr => eq r hr⟩
  have pos : ∀ r, rh < r → 0 < r ^ 2 * deriv D.T r := fun r hr => mul_pos (pow_pos (hD r hr.le).pos 2) (hD r hr.le).T'_pos
  refine hs.eq_zero_Ioi (B := fun _ => 0) (B' := fun _ => 0) (fun r hr => mul_pos (hf r hr) (pos r hr))
    (fun r hr => div_pos (pos r hr) (hf r hr)) (fun r _ => hasDerivAt_const r 0) ?_ hσ ?_ ?_
  · intro r hr
    have h1 := (hD r hr.le).pos
    have h2 := hT r hr
    have h3 : c * r * deriv (deriv D.T) r + 0 - 0 ^ 2 / (D.f r * (r ^ 2 * deriv D.T r)) = c * r * deriv (deriv D.T) r := by simp
    rw [h3]; positivity
  · have h0 := hD rh le_rfl
    have h1 : ContinuousAt (fun r => r ^ 2 * deriv D.T r) rh := (continuousAt_id.pow 2).mul h0.hasDerivAt_T'.continuousAt
    have h2 : Tendsto (fun r => ((r ^ 2 * deriv D.T r : ℝ) : ℂ)) (𝓝[>] rh) (𝓝 ((rh ^ 2 * deriv D.T rh : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (h1.tendsto.mono_left nhdsWithin_le_nhds)
    have h3 := (tendsto_conj_zero hor).mul (h2.mul hor')
    rw [zero_mul] at h3
    refine h3.congr fun r => ?_
    rw [current_zero_eq]; push_cast; ring
  · obtain ⟨C, hC⟩ := inf'
    have h1 : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun r => ((D.f r * (r ^ 2 * deriv D.T r) : ℝ) : ℂ) * u' r) :=
      ⟨C, by rw [eventually_map]; exact hC⟩
    exact ((tendsto_conj_zero inf).zero_mul_isBoundedUnder_le h1).congr fun r => (current_zero_eq _ u u' r).symm

/-- `T` is convex on `(a, ∞)` if and only if `T'' ≥ 0` there. -/
theorem convexOn_T_iff {a : ℝ} (hD : ∀ r, a < r → D.Reg r) : ConvexOn ℝ (Ioi a) D.T ↔ ∀ r, a < r → 0 ≤ deriv (deriv D.T) r := by
  constructor
  · intro hc r hr
    have hm := hc.monotoneOn_deriv fun s hs => (hD s hs).hasDerivAt_T.differentiableAt
    have h1 : 0 ≤ derivWithin (deriv D.T) (Ioi a) r := hm.derivWithin_nonneg
    rwa [(hD r hr).hasDerivAt_T'.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hr)] at h1
  · intro hT
    refine convexOn_of_deriv2_nonneg (convex_Ioi a) (fun r hr => (hD r hr).hasDerivAt_T.continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [interior_Ioi]; exact fun r hr => (hD r hr).hasDerivAt_T.differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; exact fun r hr => (hD r hr).hasDerivAt_T'.differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; exact fun r hr => hT r hr

end Lovelock
