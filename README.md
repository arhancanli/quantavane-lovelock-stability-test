# The large-multipole test is exact for static Lovelock black holes with non-positive cosmological constant

**Arhan Canli** (Quantavane). Preprint, version 1.3, 25 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

Takahashi and Soda derived master equations for the perturbations of static black holes in every Lovelock theory ([arXiv:1008.1385](https://arxiv.org/abs/1008.1385)) in terms of one function T(r), and showed that a hole is unstable at large multipole number if 2T'² − TT'' < 0 (scalar modes) or T'' < 0 (tensor modes) somewhere outside the horizon ([arXiv:1008.1618](https://arxiv.org/abs/1008.1618)). They left open whether a hole that passes this test is stable. For cosmological constant Λ ≤ 0 it is.

## Results
D = n + 2, K = 1, 0, −1 the curvature of the horizon, γ the eigenvalue of the mode on the horizon space, V the scalar potential of Takahashi and Soda.

**Theorem 1.** Let the hole be static, vacuum, free of ghosts (T' > 0), asymptotically flat or anti-de Sitter, with a non-degenerate horizon.
(a) If 1/T is convex outside the horizon, there is no growing scalar mode at any multipole.
(b) If it is not, there is one for every sufficiently large γ (Takahashi and Soda).
(c) For D ≥ 5 there is no growing mode of any type if and only if T and 1/T are both convex functions of r outside the horizon.

**Theorem 2.** The reason is an identity. With H = m + n(n+1)μ/(2T), m = γ − nK, h = HT/(r√T'), q = Hf'/(Hf' − 2H'f) and S = f h'/h + γ(1 − q)/(nr),

V + f S' − S² = (γ f/(n r)) · (2T'² − TT'')/(TT') · q².

**Corollaries.** The published large-multipole thresholds of Gauss–Bonnet black holes are the exact thresholds of mode stability. For example, asymptotically flat Gauss–Bonnet holes with positive coupling in D ≥ 7 have no growing mode at any mass. For Einstein gravity with Λ ≤ 0 the identity gives a second proof of the scalar stability in [quantavane-black-hole-stability](https://github.com/arhancanli/quantavane-black-hole-stability).

**Flat horizons.** K = 0 is included: for a black brane with T' > 0 there is no growing scalar mode with real momentum along the brane if and only if 2T'² − TT'' ≥ 0 outside the horizon. This depends only on the theory, not on the mass.

In anti-de Sitter space the boundary condition is that the conformal metric at infinity stays fixed; Section 3 of the paper gives its form for the master variables.

## New in version 1.3
- Lean 4 proofs in the folder `lean`: Theorem 2 and Lemma 1 completely, Theorem 1(a) from the master equation on. See "Lean" below for what is not formalized.
- The theorems, the proofs on paper, the programs and the numbers of the equations are unchanged.

## New in version 1.2
- A paragraph on two places in the papers of Takahashi and Soda, which J. Soda pointed out: the sentence on scalar stability in D = 6 after equation (61) of [1008.1618](https://arxiv.org/abs/1008.1618), and the scalar criterion for anti-de Sitter black branes, equation (9) of [1108.5041](https://arxiv.org/abs/1108.5041). Theorem 1(a) proves the direction "criterion satisfied, so no growing scalar mode" in both cases, including the case in which 2T'² − TT'' is zero at some radius. For branes this is meant for real momentum in the rest frame.
- A remark on flat horizons.
- J. Soda has independently checked and reproduced the identity of Theorem 2 (private communication, 25 December 2026).
- The theorems, the proofs, the programs and the numbers of the equations are unchanged.

## Limits
- Single modes of the linearised equations. No decay rate, no bound for sums of infinitely many modes, no non-linear statement.
- Λ ≤ 0 only; for Λ > 0 see [quantavane-lovelock-de-sitter-stability](https://github.com/arhancanli/quantavane-lovelock-de-sitter-stability). For Λ > 0 there are instabilities at l = 2 that the large-multipole test does not see (Cuyubamba, Konoplya, Zhidenko, [arXiv:1604.03604](https://arxiv.org/abs/1604.03604)).
- Real multipole number, or for branes real momentum in the rest frame. In D = 5 the bound |λ_GB| ≤ 1/8 is meant in this sense. Buchel, Hoult and Kovtun ([arXiv:2606.19049](https://arxiv.org/abs/2606.19049)) show that boosted branes are unstable for λ_GB outside [−7/36, 9/100], so also for 9/100 < λ_GB ≤ 1/8. Mode stability here does not mean that the theory is causal.
- No charge, no rotation (for slow rotation with Λ > 0 see [quantavane-rotating-lovelock-black-holes](https://github.com/arhancanli/quantavane-rotating-lovelock-black-holes)). With charge the criterion is false in general (counterexample with Λ = 0 in the repository named above).
- The master equations are cited. The scalar and tensor equations were tested in the full field equations for Gauss–Bonnet gravity in D = 5, 6 (program 4); with a cubic term, the scalar, tensor and vector equations were tested in D = 7 (program `field_equations_neutral.py` in the repository named above, added in version 1.1); with higher terms they are used as printed.

## Credits
- Takahashi and Soda: the master equations, the function T, instability at large multipole number if the criterion is violated, the necessary and sufficient condition for tensor modes, and the vector modes.
- Dotti, Gleiser, Beroiz; Takahashi and Soda; Konoplya and Zhidenko (1701.01652); Buchel, Escobedo, Myers, Paulos, Sinha, Smolkin (0911.4257): the thresholds at large multipole number or momentum. Andrade, Cáceres and Keeler (1610.06078): the same thresholds for spherical anti-de Sitter holes in D = 5, as conditions of hyperbolicity.
- Reall, Tanahashi and Way (1406.3379): the effective speeds of gravitons. "T and 1/T convex" says that their c_T and c_S are not negative.
- Konoplya and Zhidenko (0802.0267): numerical stability in D = 5 to 11. Two papers (1008.1618 for D = 6, 1705.07732 for D = 5) state special cases of (a) without a proof for all multipoles.
- A. D. Ignatius (Zenodo, [25172862](https://doi.org/10.5281/zenodo.25172862), December 2026): computer-assisted certificates for the scalar modes of flat spherical holes in D = 5 and 6. An earlier record on large multipole number for spherical Lovelock holes ([24666069](https://doi.org/10.5281/zenodo.24666069), 30 November 2026) is no longer available; only its title and catalogue entry could be read.

We have not found (a) or the identity in the literature. Section 1.6 of the paper lists where we looked and where we did not.

## Programs
Details are in `programs/README.txt`. About a second or less each. The proofs do not depend on them.

| Program | What it does |
|---|---|
| `check_identity.py` | Theorem 2 from the printed potential, random Lovelock backgrounds up to fifth order, exact fractions |
| `check_symbolic.py` | Theorem 2 as an identity between polynomials with all letters free |
| `check_einstein.py` | the Einstein case and the potential of Kodama and Ishibashi |
| `check_field_equations.py` | the scalar and tensor master equations in the full linearised Gauss–Bonnet field equations, D = 5, 6 |
| `check_boundary.py` | regularity at the horizon, and the conformal boundary metric |
| `check_thresholds.py` | effective speeds, Gauss–Bonnet thresholds, comparison with printed numbers |
| `check_modes.py` | illustration in floating point: number of growing modes on both sides of the threshold |

## Lean
The folder `lean` contains 92 theorems for Lean 4.35.0 with Mathlib, no `sorry`, only the axioms `propext`, `Classical.choice`, `Quot.sound`. The workflow `Lean` compiles them, prints the axioms and replays the files through the kernel. `lean/README.md` lists each statement with its Lean name and hypotheses.

| | |
|---|---|
| Formalized completely | Theorem 2 (the identity) and Lemma 1 (signs) |
| Formalized from the master equation on, with the boundary conditions of a growing mode as hypotheses | Theorem 1(a); branes with M ≥ 0; Gauss–Bonnet holes in D ≥ 6 and Einstein gravity, scalar modes; no growing vector mode; no growing tensor mode if T is convex |
| Not formalized | the linearised field equations and the master equations; Lemmas 2 and 3 (growing modes satisfy these boundary conditions); Theorem 1(b) and every existence of a growing mode; the thresholds of the Gauss–Bonnet corollary and D = 5 |

So the Lean files alone do not prove that a black hole has no growing mode.

## Status
Not peer reviewed. The identity of Theorem 2 has been checked by J. Soda (private communication, 25 December 2026). Nobody outside the project has checked the rest, in particular the boundary conditions and the proof of Theorem 1. A part of the proofs has been formalized in Lean 4 (see "Lean"); the master equations, Lemmas 2 and 3 and Theorem 1(b) have not. AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the Lean files, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs and Lean files: MIT (`LICENSE-CODE`).
