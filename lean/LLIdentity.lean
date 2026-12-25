import LLBasic

/-!
# Theorem 2 of the paper: the closed S-deformation
-/

open Filter
open scoped Topology

namespace Lovelock

/-- The identity as a statement on real numbers. `x = H'`, `g₁ = f'`, `p = T'/T`, `s = T''/T'`. -/
theorem identity_numbers {n r f g₁ H x p s γ : ℝ} (hn : n ≠ 0) (hr : r ≠ 0) (hH : H ≠ 0) (hΔ : H * g₁ - 2 * x * f ≠ 0)
    (hγ : γ = H - n * (r * g₁ - 2 * f) / 2) :
    2 * γ * f / (n * r) * (x / H + p - s / 2)
      + f * (-(2 * γ / n) * (((x * (s - 2 * p) * f + x * g₁) * (r * (H * g₁ - 2 * x * f))
          - x * f * ((H * g₁ - 2 * x * f) + r * (H * (g₁ / r + 2 * x / (n * r)) - x * g₁ - 2 * (x * (s - 2 * p)) * f)))
          / (r * (H * g₁ - 2 * x * f)) ^ 2))
      - 2 * (f * (x / H + p - 1 / r - s / 2)) * (γ / (n * r) * (1 - H * g₁ / (H * g₁ - 2 * x * f)))
      - (γ / (n * r) * (1 - H * g₁ / (H * g₁ - 2 * x * f))) ^ 2
      = γ * f / (n * r) * (2 * p - s) * (H * g₁ / (H * g₁ - 2 * x * f)) ^ 2 := by
  subst hγ
  obtain ⟨d, hd⟩ : ∃ d, d = H * g₁ - 2 * x * f := ⟨_, rfl⟩
  rw [← hd] at hΔ ⊢
  field_simp
  rw [hd]
  ring

namespace Data
namespace Reg

variable {D : Data} {r : ℝ}

/-- The part `(γ/(nr))(1 - q)` of `S` and its derivative. -/
theorem hasDerivAt_E (hD : D.Reg r) (hn : D.n ≠ 0) (hq : D.H r * deriv D.f r - 2 * deriv D.H r * D.f r ≠ 0) :
    HasDerivAt (fun s => D.γ / (D.n * s) * (1 - D.q s))
      (-(2 * D.γ / D.n) * (((deriv D.H r * (deriv (deriv D.T) r / deriv D.T r - 2 * (deriv D.T r / D.T r)) * D.f r + deriv D.H r * deriv D.f r)
          * (r * (D.H r * deriv D.f r - 2 * deriv D.H r * D.f r))
        - deriv D.H r * D.f r * ((D.H r * deriv D.f r - 2 * deriv D.H r * D.f r)
          + r * (D.H r * (deriv D.f r / r + 2 * deriv D.H r / (D.n * r)) - deriv D.H r * deriv D.f r
            - 2 * (deriv D.H r * (deriv (deriv D.T) r / deriv D.T r - 2 * (deriv D.T r / D.T r))) * D.f r)))
        / (r * (D.H r * deriv D.f r - 2 * deriv D.H r * D.f r)) ^ 2)) r := by
  have hr := hD.pos.ne'
  have dH := hD.hasDerivAt_H.differentiableAt.hasDerivAt
  have dH' := hD.hasDerivAt_H'
  have df := hD.hasDerivAt_f
  have df' := hD.hasDerivAt_f' hn
  have dΔ := (dH.mul df').sub ((dH'.const_mul 2).mul df)
  have dE := ((dH'.mul df).div ((hasDerivAt_id' r).mul dΔ) (mul_ne_zero hr hq)).const_mul (-(2 * D.γ / D.n))
  have e : (fun s => D.γ / (D.n * s) * (1 - D.q s)) =ᶠ[𝓝 r]
      fun s => -(2 * D.γ / D.n) * (deriv D.H s * D.f s / (s * (D.H s * deriv D.f s - 2 * deriv D.H s * D.f s))) := by
    filter_upwards [dΔ.continuousAt.eventually_ne hq, eventually_gt_nhds hD.pos] with s h1 h2
    have h3 : D.H s * deriv D.f s - 2 * deriv D.H s * D.f s ≠ 0 := h1
    have h4 : 1 - D.q s = -(2 * deriv D.H s * D.f s) / (D.H s * deriv D.f s - 2 * deriv D.H s * D.f s) := by
      rw [q, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]; ring
    rw [h4]
    obtain ⟨d, hd⟩ : ∃ d, d = D.H s * deriv D.f s - 2 * deriv D.H s * D.f s := ⟨_, rfl⟩
    rw [← hd] at h3 ⊢
    have h2' := h2.ne'
    field_simp
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq dE e) ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

theorem differentiableAt_S (hD : D.Reg r) (hn : D.n ≠ 0) (hH : D.H r ≠ 0) (hq : D.H r * deriv D.f r - 2 * deriv D.H r * D.f r ≠ 0) :
    DifferentiableAt ℝ D.S r := (hD.differentiableAt_S₀ hH).add (hD.hasDerivAt_E hn hq).differentiableAt

/-- **Theorem 2 of the paper**, equation (3): `V + f S' - S² = (γf/(nr)) ((2T'² - TT'')/(TT')) q²`, at every radius where `H` and the denominator
`Hf' - 2H'f` of `q` are not zero. (The paper also asks for `f' ≠ 0`; this is not needed.) The potential `V` is defined by (5) of the paper. -/
theorem identity (hD : D.Reg r) (hn : D.n ≠ 0) (hH : D.H r ≠ 0) (hq : D.H r * deriv D.f r - 2 * deriv D.H r * D.f r ≠ 0) :
    D.V r + D.f r * deriv D.S r - D.S r ^ 2
      = D.γ * D.f r / (D.n * r) * ((2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) / (D.T r * deriv D.T r)) * D.q r ^ 2 := by
  have h1 := hD.T_pos.ne'
  have h2 := hD.T'_pos.ne'
  have e1 : deriv D.S r = deriv D.S₀ r + deriv (fun s => D.γ / (D.n * s) * (1 - D.q s)) r :=
    deriv_add (hD.differentiableAt_S₀ hH) (hD.hasDerivAt_E hn hq).differentiableAt
  have e2 : D.S r = D.S₀ r + D.γ / (D.n * r) * (1 - D.q r) := rfl
  have e3 : (2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) / (D.T r * deriv D.T r)
      = 2 * (deriv D.T r / D.T r) - deriv (deriv D.T) r / deriv D.T r := by field_simp
  have key := identity_numbers (p := deriv D.T r / D.T r) (s := deriv (deriv D.T) r / deriv D.T r) hn hD.pos.ne' hH hq hD.γ_eq
  have e4 : deriv (deriv D.T) r / (2 * deriv D.T r) = deriv (deriv D.T) r / deriv D.T r / 2 := by field_simp
  rw [V, hD.deriv_mul_h_div hH, e1, e2, (hD.hasDerivAt_E hn hq).deriv, e3, S₀, hD.deriv_h_div hH, e4, q, ← key]
  ring

/-- With `S₀` alone: `V + f S₀' - S₀² = (2γf/(nr)) (rh)'/(rh)`, by definition of `V`. -/
theorem identity₀ (D : Data) (r : ℝ) :
    D.V r + D.f r * deriv D.S₀ r - D.S₀ r ^ 2 = 2 * D.γ * D.f r / (D.n * r) * (deriv (fun s => s * D.h s) r / (r * D.h r)) := by
  rw [V]; ring

/-- **The sign of the deformed potential** at one radius with `f > 0`, `q ≠ 0`, for `n > 0` and `γ > 0`: `V + f S' - S² ≥ 0` if and only if
`2T'² - TT'' ≥ 0`. -/
theorem deformed_nonneg_iff (hD : D.Reg r) (hn : 0 < D.n) (hγ : 0 < D.γ) (hf : 0 < D.f r) (hH : D.H r ≠ 0) (hf' : deriv D.f r ≠ 0)
    (hq : D.H r * deriv D.f r - 2 * deriv D.H r * D.f r ≠ 0) :
    0 ≤ D.V r + D.f r * deriv D.S r - D.S r ^ 2 ↔ 0 ≤ 2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r := by
  have h0 := hD.pos
  have h1 := mul_pos hD.T_pos hD.T'_pos
  have h2 : 0 < D.q r ^ 2 := pow_pos (abs_pos.mpr (div_ne_zero (mul_ne_zero hH hf') hq)) 2 |>.trans_eq (sq_abs _)
  have h3 : 0 < D.γ * D.f r / (D.n * r) := by positivity
  rw [hD.identity hn.ne' hH hq, mul_nonneg_iff_of_pos_right h2, mul_nonneg_iff_of_pos_left h3, le_div_iff₀ h1, zero_mul]

/-- If `2T'² - TT'' ≥ 0` at a radius with `f ≥ 0`, then the deformed potential is not negative there (`n > 0`, `γ ≥ 0`). -/
theorem deformed_nonneg (hD : D.Reg r) (hn : 0 < D.n) (hγ : 0 ≤ D.γ) (hf : 0 ≤ D.f r) (hH : D.H r ≠ 0)
    (hq : D.H r * deriv D.f r - 2 * deriv D.H r * D.f r ≠ 0) (hT : 0 ≤ 2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) :
    0 ≤ D.V r + D.f r * deriv D.S r - D.S r ^ 2 := by
  have h0 := hD.pos
  have h1 := mul_pos hD.T_pos hD.T'_pos
  rw [hD.identity hn.ne' hH hq]
  positivity

end Reg

/-- **Theorem 2 of the paper** on an open set `U` of radii, with the assumptions written as in the paper: `T > 0`, `T' > 0`, `T` of class `C³`,
`f` differentiable and `r f' = 2f - 2K + (n+1)μ/T` on `U`. -/
theorem identity_on (D : Data) {U : Set ℝ} (hU : IsOpen U) (h0 : ∀ r ∈ U, 0 < r) (hT : ContDiffOn ℝ 3 D.T U) (hT0 : ∀ r ∈ U, 0 < D.T r)
    (hT1 : ∀ r ∈ U, 0 < deriv D.T r) (hf : DifferentiableOn ℝ D.f U)
    (hfe : ∀ r ∈ U, r * deriv D.f r = 2 * D.f r - 2 * D.K + (D.n + 1) * D.μ / D.T r) (hn : D.n ≠ 0) :
    ∀ r ∈ U, D.H r ≠ 0 → D.H r * deriv D.f r - 2 * deriv D.H r * D.f r ≠ 0 →
      D.V r + D.f r * deriv D.S r - D.S r ^ 2
        = D.γ * D.f r / (D.n * r) * ((2 * deriv D.T r ^ 2 - D.T r * deriv (deriv D.T) r) / (D.T r * deriv D.T r)) * D.q r ^ 2 :=
  fun _ hr hH hq => (reg_of_isOpen hU h0 hT hT0 hT1 hf hfe hr).identity hn hH hq

end Data
end Lovelock
