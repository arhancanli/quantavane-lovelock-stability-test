# Lean proofs for the paper: the S-deformation of the scalar master equation

Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (`lake-manifest.json` is included). No `sorry`, no `native_decide`, no added axiom, no option raised.
`LLAxioms.lean` prints the definitions, the main statements and the axioms used by every theorem: `propext`, `Classical.choice`, `Quot.sound`.

"The paper" is A. Canli, "The large-multipole test is exact for static Lovelock black holes with non-positive cosmological constant" (version 1.3, 25 December 2026),
in the folder `paper`. TS3, TS4, TS5 are the papers of Takahashi and Soda in its list of references. Equation numbers are those of the paper.

**What is formalised is the analysis of the radial equations.** The master equations are taken from Takahashi and Soda as printed; they are not derived from the linearised
field equations. The boundary conditions of a growing mode are hypotheses on the solution of the radial equation. **So these files do not prove that a black hole is
stable.** They prove Theorem 2 of the paper completely, Lemma 1 completely, and the part of Theorem 1(a) that follows after the master equation and the boundary conditions.

## Notation

`Data` holds the numbers n = D - 2, K, mu, gamma and the functions T, f. `Data.H`, `Data.h`, `Data.q`, `Data.S₀`, `Data.S`, `Data.V` are H, h, q, S_0, S and the potential V, with
the formulas of the paper: V is equation (5), H, h, q, S are those of Theorem 2. A prime in the paper is `deriv` in Lean.

`Data.Reg r` are the assumptions of Theorem 2 at one radius r > 0: T is C^3 at r, T > 0, T' > 0, f is differentiable near r, and equation (2), r f' = 2f - 2K + (n+1) mu/T, holds near r.

`LovelockHole` is (H1) and (H2) for a polynomial W and a function psi: n >= 2, W(psi) = mu/r^(n+1), psi of class C^3 for r >= r_h, W'(psi) > 0, psi -> psi_inf <= 0, W'(psi_inf) > 0,
f = K - r^2 psi with f(r_h) = 0 < f'(r_h) and f > 0 for r > r_h, and T' > 0 for T = r^(n-1) W'(psi). The equation for psi is assumed near every r >= r_h, so also a little inside the horizon;
there it only fixes the smooth continuation of psi. K is any real number.

`Exterior` is the list of facts on T and f that the main proof uses. `LovelockHole.exterior` proves them from (H1) and (H2), with gamma > max(nK, 0).

## Theorem 2, the identity

| statement in the paper | Lean name (file) | what is assumed |
| --- | --- | --- |
| **Theorem 2**, (3): V + f S' - S^2 = (gamma f/(n r)) ((2T'^2 - T T'')/(T T')) q^2 | `Data.Reg.identity` at one radius, `Data.identity_on` on an open set (LLIdentity) | `Data.Reg`; n, H and the denominator H f' - 2H'f of q are not zero. The paper also asks for f' nonzero; this is not needed |
| the algebra behind it | `identity_numbers` (LLIdentity) | real numbers |
| the relations (6) and the derivatives of H, H', f', h, g | `Data.Reg.γ_eq`, `hasDerivAt_f'`, `hasDerivAt_H`, `hasDerivAt_H'`, `hasDerivAt_h`, `hasDerivAt_g` (LLBasic, LLMain) | `Data.Reg` |
| sign of the deformed potential: V + f S' - S^2 >= 0 if and only if 2T'^2 - T T'' >= 0 | `Data.Reg.deformed_nonneg_iff`, `Data.Reg.deformed_nonneg` (LLIdentity) | at one radius; n, gamma, f > 0, H and f' and the denominator not zero |
| check of the definition of V: for the Schwarzschild hole in D = 4 it is the potential of Zerilli | `V_schwarzschild` (LLExample) | r > 0, c r + 3m not zero, gamma = 2c + 2 |

## Lemma 1 and Theorem 1(a)

| statement in the paper | Lean name (file) | what is assumed |
| --- | --- | --- |
| **Lemma 1**: H > 0; for mu > 0 also f' > 0 and 0 < q <= 1 | `Exterior.H_pos`, `Exterior.f'_pos`, `Exterior.q_mem` (LLPositivity) | `Exterior` |
| 1/T is convex if and only if 2T'^2 - T T'' >= 0 | `convexOn_one_div_iff` (LLPositivity) | `Data.Reg` on (a, infinity) |
| the master equation in the simple form (8) for u = h Psi | `MasterSolution.simple_form`, `flux_eq` (LLMain) | `Exterior` |
| the energy argument: (p u')' = (Q + sigma^2 w) u, Q + B' - B^2/p >= 0, boundary terms zero, Re sigma > 0 imply u = 0 | `RadialSolution.eq_zero`, `eq_zero_Ioi`, `eq_zero_Ioo` (LLEnergy) | p, w > 0; u is complex, sigma is complex |
| (16), (17): the integral identity on a finite interval [a, b], with its boundary terms | `RadialSolution.integral_identity` (LLEnergy) | continuous coefficients on [a, b] |
| **Theorem 1(a) after the master equation**: if 1/T is convex, a solution Psi of f (f Psi')' = (V + sigma^2) Psi with Re sigma > 0 and the boundary conditions below is zero | `no_growing_scalar_mode`, `no_growing_scalar_mode_of_convex` (LLMain); from (H1), (H2): `LovelockHole.no_growing_scalar_mode` (LLLovelock) | both signs of mu; every gamma > max(nK, 0) |
| the conditions at the horizon follow from Psi = e^(sigma r_*) times a function that is bounded with its derivative | `horizon_of_regular` (LLMain) | r_* -> -infinity at the horizon is a hypothesis |

*Boundary conditions* (`BoundaryConditions`), with u = h Psi. At the horizon Psi -> 0 and f Psi' -> 0. At infinity u is bounded and f r^2 g u' -> 0, which is (12); this quantity is
(f Psi' + S_0 Psi)/h by `flux_eq`. By Lemmas 2 and 3 and Section 5 of the paper growing modes have these properties, for psi_inf < 0 and for psi_inf = 0. That step is not formalised.

*Proof.* The paper integrates the energy. In Lean the current conj(Psi)(f Psi' + S Psi) is differentiated instead: its real and its imaginary part are monotone and tend to zero at both ends. So no integral has to converge.
For mu <= 0 the function S_0 is used instead of S, as in the paper.

## Special theories

| statement in the paper | Lean name (file) | what is assumed |
| --- | --- | --- |
| the field equation (2) and the limits at infinity follow from W(psi) = mu/r^(n+1) | `LovelockHole.exterior` (LLLovelock) | (H1), (H2) |
| remark on flat horizons: 2T'^2 - T T'' = (r^(2n-4)/W'^2) M(psi) for every K | `LovelockHole.convexity_eq` (LLLovelock) | (H1), (H2) |
| the same remark: branes with M >= 0 on (psi_inf, 0) have no growing scalar mode | `LovelockHole.brane_no_growing_scalar_mode` (LLLovelock) | K = 0, master equation and boundary conditions as above. The converse is not formalised |
| (61) of TS4: for Gauss-Bonnet gravity in D = 6 M is a perfect square; its zero is at a_2 psi = (sqrt 5 - 1)/6 | `M_square`, `M_square_flat`, `M_square_flat_zero` (LLLovelock) | W = psi + alpha psi^2 - lambda; for the zero lambda = 0 and W' > 0 |
| Corollary 3, only the scalar modes and only D >= 6: M >= 0, so no growing scalar mode, for both signs of alpha | `M_gaussBonnet_nonneg`, `gaussBonnet_no_growing_scalar_mode` (LLLovelock) | (H1), (H2), master equation and boundary conditions as above |
| Corollary 4: Einstein gravity, no growing scalar mode, and the formula V + f S' - S^2 = (gamma f/r^2) q^2 | `einstein_no_growing_scalar_mode` (LLLovelock), `einstein_identity` (LLExample) | the same; for the formula mu > 0 |
| the assumptions can be satisfied: Schwarzschild hole, D = 4, l = 2 | `schwarzschild`, `schwarzschild_exterior` (LLLovelock) | |
| Theorem 1(c), only "no growing vector mode" | `no_growing_vector_mode` (LLModes) | the printed radial equation; boundary conditions as hypotheses |
| Theorem 1(c), only "no growing tensor mode if T is convex" | `no_growing_tensor_mode`, `convexOn_T_iff` (LLModes) | the same |

## What is not formalised

- The linearised field equations, the decomposition into harmonics, the gauge, and the master equations of Takahashi and Soda (scalar, vector, tensor). They are the starting point.
- Lemma 2 (regularity at the future horizon) and Lemma 3 (the conformal boundary metric): that a growing mode satisfies the boundary conditions used here. Only the small step `horizon_of_regular` is proved.
- The bounds gamma > nK, kappa > 0 and 2K + gamma_t >= 0 for the harmonics on the horizon. They are hypotheses.
- Theorem 1(b) and the direction of 1(c) that gives instability: no growing mode is constructed.
- Corollary 3 as a criterion (the thresholds in y_h), the case D = 5, and its statement that (H1) and (H2) hold.
- The remark on pure Lovelock gravity, the last remark of Section 5, and the relation to other work.

## To check

    lake exe cache get
    lake build
    lake env lean LLAxioms.lean > axioms.txt
    python3 check_axioms.py axioms.txt

The workflow `.github/workflows/lean.yml` does the same and replays all files through the kernel with `leanchecker`.
