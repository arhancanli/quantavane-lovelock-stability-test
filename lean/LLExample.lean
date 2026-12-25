import LLModes

/-!
# Two checks of the definitions

For the Schwarzschild hole in `D = 4` the potential `V` of the paper is the potential of Zerilli. For Einstein gravity the identity takes the form of
Corollary 4.
-/

open Set Filter
open scoped Topology

namespace Lovelock

/-- `D = 4`, `K = 1`, `T = r`, `f = 1 - 2m/r`, `γ = 2c + 2`; for `γ = l(l+1)` this is `c = (l-1)(l+2)/2`. -/
noncomputable def schwarzschildData (m c : ℝ) : Data where
  n := 2
  K := 1
  μ := 2 * m
  γ := 2 * c + 2
  T := fun r => r
  f := fun r => 1 - 2 * m / r

variable {m c r : ℝ}

theorem schwarzschildData_deriv_T : deriv (schwarzschildData m c).T = fun _ => 1 := (deriv_id'' : (deriv fun x : ℝ => x) = fun _ => 1)

theorem schwarzschildData_reg (hr : 0 < r) : (schwarzschildData m c).Reg r := by
  have hT := schwarzschildData_deriv_T (m := m) (c := c)
  have hf : ∀ s : ℝ, 0 < s → HasDerivAt (schwarzschildData m c).f (2 * m / s ^ 2) s := by
    intro s hs
    refine HasDerivAt.congr_deriv (f := (schwarzschildData m c).f) (((hasDerivAt_const s (2 * m)).fun_div (hasDerivAt_id' s) hs.ne').const_sub 1) ?_
    ring
  refine ⟨hr, (contDiffAt_id : ContDiffAt ℝ 3 (fun x : ℝ => x) r), hr, by rw [hT]; exact one_pos, ?_, ?_⟩
  · filter_upwards [eventually_gt_nhds hr] with s hs using (hf s hs).differentiableAt
  · filter_upwards [eventually_gt_nhds hr] with s hs
    have h1 := hs.ne'
    rw [(hf s hs).deriv]
    simp only [schwarzschildData]
    field_simp
    ring

/-- **The potential `V` of the paper is Zerilli's potential** in the case of the Schwarzschild hole:
`V = 2f (c²(c+1)r³ + 3c²m r² + 9c m² r + 9m³) / (r³ (c r + 3m)²)`. -/
theorem V_schwarzschild (hr : 0 < r) (hc : c * r + 3 * m ≠ 0) :
    (schwarzschildData m c).V r
      = 2 * (1 - 2 * m / r) * (c ^ 2 * (c + 1) * r ^ 3 + 3 * c ^ 2 * m * r ^ 2 + 9 * c * m ^ 2 * r + 9 * m ^ 3) / (r ^ 3 * (c * r + 3 * m) ^ 2) := by
  have hT := schwarzschildData_deriv_T (m := m) (c := c)
  have hT' : deriv (deriv (schwarzschildData m c).T) = fun _ => 0 := by rw [hT]; exact deriv_const' (1 : ℝ)
  have hTr : ∀ s, (schwarzschildData m c).T s = s := fun _ => rfl
  have hHs : ∀ s : ℝ, 0 < s → (schwarzschildData m c).H s = 2 * (c * s + 3 * m) / s := by
    intro s hs
    have h1 := hs.ne'
    simp only [Data.H, schwarzschildData]
    field_simp
    ring
  have hH' : ∀ s : ℝ, 0 < s → deriv (schwarzschildData m c).H s = -(6 * m) / s ^ 2 := by
    intro s hs
    have h1 := hs.ne'
    rw [(schwarzschildData_reg hs).deriv_H, hT, hTr]
    simp only [schwarzschildData]
    field_simp
    ring
  have hr0 := hr.ne'
  have hH : (schwarzschildData m c).H r ≠ 0 := by rw [hHs r hr]; exact div_ne_zero (mul_ne_zero two_ne_zero hc) hr0
  have hcont : ContinuousAt (fun s : ℝ => c * s + 3 * m) r := by fun_prop
  have e : (schwarzschildData m c).S₀ =ᶠ[𝓝 r] fun s => -(3 * m * (s - 2 * m)) / (s ^ 2 * (c * s + 3 * m)) := by
    filter_upwards [eventually_gt_nhds hr, hcont.eventually_ne hc] with s hs hcs
    have h1 := hs.ne'
    have hcs' : c * s + 3 * m ≠ 0 := hcs
    have h2 : (schwarzschildData m c).H s ≠ 0 := by rw [hHs s hs]; exact div_ne_zero (mul_ne_zero two_ne_zero hcs') h1
    rw [Data.S₀, (schwarzschildData_reg hs).deriv_h_div h2, hH' s hs, hHs s hs, hT', hT, hTr]
    simp only [schwarzschildData]
    field_simp
    ring
  have d1 : HasDerivAt (fun s : ℝ => -(3 * m * (s - 2 * m)) / (s ^ 2 * (c * s + 3 * m))) _ r :=
    (((hasDerivAt_id' r).sub_const (2 * m)).const_mul (3 * m)).fun_neg.fun_div
      ((hasDerivAt_pow 2 r).fun_mul (((hasDerivAt_id' r).const_mul c).add_const (3 * m))) (mul_ne_zero (pow_ne_zero 2 hr0) hc)
  rw [Data.V, (schwarzschildData_reg hr).deriv_mul_h_div hH, (d1.congr_of_eventuallyEq e).deriv, e.eq_of_nhds, hH' r hr, hHs r hr, hT', hT, hTr]
  simp only [schwarzschildData]
  push_cast
  -- `X = c r + 3m` as a letter of its own, and `c = (X - 3m)/r`: then only `r` and `X` are in the denominators
  obtain ⟨X, hX⟩ : ∃ X, X = c * r + 3 * m := ⟨_, rfl⟩
  have hcX : c = (X - 3 * m) / r := by rw [hX, eq_div_iff hr0]; ring
  rw [← hX] at hc ⊢
  rw [hcX]
  field_simp
  ring

/-- **Corollary 4 of the paper**, the formula: for Einstein gravity and `μ > 0`, `V + f S' - S² = (γ f / r²) q²` for all `r ≥ rh`. -/
theorem einstein_identity {n : ℕ} {K μ γ rh ψinf l : ℝ} {ψ : ℝ → ℝ} (h : LovelockHole n K μ rh ψinf (gaussBonnet 0 l) ψ) (hγ : 0 < γ)
    (hK : n * K < γ) (hμ : 0 < μ) (hr : rh ≤ r) :
    (lovelockData n K μ γ (gaussBonnet 0 l) ψ).V r + (lovelockData n K μ γ (gaussBonnet 0 l) ψ).f r * deriv (lovelockData n K μ γ (gaussBonnet 0 l) ψ).S r
        - (lovelockData n K μ γ (gaussBonnet 0 l) ψ).S r ^ 2
      = γ * (lovelockData n K μ γ (gaussBonnet 0 l) ψ).f r / r ^ 2 * (lovelockData n K μ γ (gaussBonnet 0 l) ψ).q r ^ 2 := by
  have hE := h.exterior hγ hK
  have hR := hE.reg r hr
  have h0 := hR.pos.ne'
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h.two_le
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h1 : (gaussBonnet 0 l).derivative.eval (ψ r) = 1 := by rw [gaussBonnet_eval₁]; ring
  have hT : (lovelockData n K μ γ (gaussBonnet 0 l) ψ).T r = r ^ (n - 1) := by simp only [lovelockData]; rw [h1, mul_one]
  have hT' : deriv (lovelockData n K μ γ (gaussBonnet 0 l) ψ).T r = r ^ (n - 1) / r * (n - 1) := by
    rw [(h.hasDerivAt_T (γ := γ) hr).self_of_nhds.deriv, A, h1, gaussBonnet_eval₂]; ring
  have h2 : (lovelockData n K μ γ (gaussBonnet 0 l) ψ).n = n := rfl
  have h3 : (lovelockData n K μ γ (gaussBonnet 0 l) ψ).γ = γ := rfl
  have hP : r ^ (n - 1) ≠ 0 := pow_ne_zero _ h0
  have e : r ^ (2 * n - 4) = r ^ (n - 1) * r ^ (n - 1) / r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h0), ← pow_add, ← pow_add]; congr 1; have := h.two_le; omega
  rw [hR.identity hn0 (hE.H_pos hr).ne' (hE.den_pos hμ hr).ne', h.convexity_eq hr, M_einstein, h1, hT, hT', e, h2, h3]
  field_simp

end Lovelock
