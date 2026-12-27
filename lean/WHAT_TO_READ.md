# What to read

Theorem numbers follow version 1 of *No Wall Is Rough Enough to Carry All the Dry Grain in a Silo*.

## The short way

1. `RegistryChallenge.lean` contains the 7 compared headline 3D continuum virial and moment theorems and every definition they depend on, in one self-contained file importing Mathlib only.
2. `GranularArching/Defs.lean` holds the canonical definitions of the library. Every definition in `RegistryChallenge.lean` matches `GranularArching/Defs.lean` verbatim.
3. `CLAIM_MAP.tsv` maps the 7 compared headline theorems (`comparator = yes`), 56 additional audited library declarations (`comparator = no`: eikonal and interior-ball uniqueness theorems, cylindrical limits, Drucker-Prager and heterogeneous cone results, Lemmas 1 to 5, supporting algebraic results, 8 geometric evaluations, and 5 compiled non-vacuity witnesses), and 6 unmapped (`NOT-FORMALIZED`) paper items.

## The definitions

1. **Vectors, stress tensors and tractions (`GranularArching/Defs.lean`, Section 1).** Positions and tractions live on `Vec3 = Fin 3 -> ℝ` and `Vec2 = Fin 2 -> ℝ`; stress fields take values in `Mat3 = Matrix (Fin 3) (Fin 3) ℝ`. `normalStress sigma n = n . (sigma n)`, `shearTraction sigma n = sigma n - normalStress sigma n • n`, `horizShear sigma = ![sigma 0 2, sigma 1 2]`, and `frobInner A B = sum_{i,j} A_{ij} B_{ij}`.
2. **Yield cones (`Defs.lean`, Section 2).** `InMohrCoulombZero phi sigma` asserts that `sigma` is real symmetric (`IsHermitian`), positive semidefinite, and satisfies `lambda_i <= K_p(phi) lambda_j` for all eigenvalues `i, j : Fin 3`. `InMohrCoulomb phi c sigma` is the shifted cone `InMohrCoulombZero phi (sigma + (c / tan phi) • 1)`. `InDruckerPrager alphaDP kDP sigma` asserts symmetry, `sqrt(J_2(sigma)) <= alpha_DP I_1(sigma) + k_DP`, and `0 <= I_1(sigma) + k_DP / alpha_DP`.
3. **Closed-form thresholds and hopper exponents (`Defs.lean`, Section 3).** `K_plus`, `K_minus`, `muCrit`, `expQuot`, `expQuotPos`, `Phi_m`, `muHop`, `K_hop_plus`, `K_hop_minus`, `mHopPlus`, and `mHopMinus` match the paper's explicit algebraic formulas.
4. **Domains, Euclidean boundary distance, and continuum predicates (`Defs.lean`, Section 4).** `siloDomain D H`, `siloBoundaryMeasure D mu_perim H`, `eikonalSolid D H phi`, `eikonalBoundaryMeasure D H phi`, `hopperDomain Z0 H alpha`, `moundDomain B h`, `openBall3 x0 R`, and `closedBall3 x0 R` are built on Mathlib's `MeasureTheory.volume`. `distBoundary D p` uses the Euclidean (`ell^2`) distance to `frontier D` via `WithLp.toLp 2 : Vec2 -> EuclideanSpace ℝ (Fin 2)`. `SatisfiesGaussGreen` is passed as an explicit hypothesis on all 7 compared theorems; `HasEikonalRoofRepresentation` and `HasConePreservingMollification` are used only on uncompared library theorems.

## How the proofs go

1. **Spectral and cone lemmas (`GranularArching/Lemmas/`).**
   - `MohrCoulomb.lean` proves Lemma 1 (equivalence between the eigenvalue ratio `lambda_max <= K_p lambda_min` on the shifted tensor `sigma + (c / tan phi) • 1` and the plane traction condition `sigma_nn >= -c / tan phi`, `|tau_n| <= sigma_nn tan phi + c` for all unit vectors `n`), plus the trace-to-normal bound and zero-trace vanishing lemma.
   - `ConeExtremals.lean` proves Lemma 2 directly from Mathlib's real spectral theorem (`Matrix.IsHermitian.spectral_theorem`), without assuming the von Neumann trace inequality.
   - `Thresholds.lean` proves Lemma 3 (exact closed-form thresholds `K_+(phi, eta)` and `K_-(phi, eta)` via explicit `SO(3)` diagonalization of `A(K, xi)`), `K_plus_zero` / `K_minus_zero`, strict monotonicity of `eta * K_-(phi, eta)`, and horizontal-rotation virial bounds.
   - `WallAndBracket.lean` proves Lemma 4 (3D Coulomb wall-cone inequalities, general and mobilized) and Lemma 5 (2D and 3D rotational stress brackets).
2. **Calculus, Fubini volume integrals, Euclidean disk eikonal integral, and geometric formulas (`GranularArching/Theorems/`).**
   - `CalculusHelpers.lean` proves `ContDiffOn ℝ 1` smoothness and exact `frobInner (gradVec v x) sigma` formulas for the exponential and polynomial test fields, plus 1D exponential and power-law integrals (power-law test-field smoothness and gradients live in `Hopper.lean`).
   - `VolumeHelpers.lean` proves all 3D domain integrals directly from Mathlib's Fubini theorem (`MeasureTheory.volume_preserving_piFinSuccAbove`) and 2D ball area (`EuclideanSpace.volume_ball_fin_two`): `integral_siloDomain_exp`, `integral_siloDomain_exp_neg`, `volume_real_eikonalSolid`, `volume_disk2`, and `integral_hopperDomain_rpow`.
   - `DiskEikonal.lean` proves `distBoundary_disk2` (`d_{partial B_R}(p) = R - |p|_2` for `R > 0`, `p in disk2 R`), `volume_eikonalCapProj_disk2`, `volume_real_eikonalRoofProj_disk2` (projected roof area `pi R^2`), and `integral_eikonalHeight_disk2` (`(1/3) pi R^3 / tan phi` via layer-cake integration and `volume_disk2`).
   - `GeometryIntegrals.lean` proves 1D/algebraic geometric formulas (circle/square/ellipse corner factors, 1D deep eikonal integrals, and cone/wedge moments).
3. **Main theorem modules (`GranularArching/Theorems/`).**
   - `SiloFloor.lean` proves `theorem_1A_virial_floor` (compared), plus `theorem_1B_eikonal_floor`, `theorem_1B_disk_floor`, `corollary_1_1_silo_refute_passive_janssen`, `floor_moment_abs_le`, and supporting algebraic corollaries.
   - `SiloUpper.lean` proves `theorem_2A_mobilized_envelope` and `theorem_2B_reverse_janssen` (both compared), plus `theorem_2B_no_self_locking`.
   - `Hopper.lean` and `HopperLimit.lean` prove `theorem_3_1_hopper_lower` and `theorem_3_2_hopper_upper` (both compared), plus `theorem_3_3_outlet_eikonal_floor`, `theorem_3_4_cylindrical_limit_roots`, and `theorem_3_4_cylindrical_limit_exp` (`0 < tan delta_w < cot phi`).
   - `Sandpile.lean` proves `theorem_4_1_identities`, weighted Cauchy-Schwarz (`weighted_cauchy_schwarz`), and the compared continuum theorems `theorem_4_2_sandpile_bracket` and `theorem_4_3_sandpile_base_friction` directly from `SatisfiesGaussGreen`.
   - `DruckerPrager.lean` proves `theorem_5B_cone_inclusion`, `theorem_5B_sharp_witness` (`diag(1 + s, 1 + s^2, 1 - s)`), and `theorem_5B_sharp_bracket` (`k_DP = 0`).
   - `Unification.lean` proves the trapdoor specializations (`theorem_5A_*`) and pointwise heterogeneous cone lemmas (`theorem_5C_*`).
   - `BoundaryTrace.lean` proves the final scalar flat-face limit step (`proposition_2_1_flat_trace_transmission`).
   - `Witnesses.lean` proves five concrete non-vacuity witnesses, including `witness_cube_gauss_green` proving `SatisfiesGaussGreen` (zero body force), `InMohrCoulombZero`, and `bottomForce = p > 0` for `sigma = p • 1` (`p > 0`) on `(0, 1)^3` directly from Mathlib's Fubini theorem and FTC.

## Notes on single statements

1. **`SatisfiesGaussGreen`.** Passed as an explicit hypothesis on all 7 compared theorems; Lean does not separately require Lipschitz domain regularity, identify abstract boundary measures with Hausdorff surface measure, identify `t_n` with `sigma n`, or identify `nWall` with the outward normal of `partial D`.
2. **Boundary-trace and wall-frame hypotheses.** Proposition 2.1's collar construction, curved `C^2` patches, automatic `mu_{w,eff}` wall-friction cap, and cohesionless basal compression derivation are not formalized; Theorems 1A, 2A, 2B (ceiling), 3(1), and 3(2) assume `M(0) = 0`, Theorem 2A assumes `H_sup > 0`, Theorems 3(1)–(2) assume rotated wall-frame traction relations, and `theorem_4_3_sandpile_base_friction` assumes nonnegative basal pressure alongside basal Coulomb friction.
3. **Omitted sub-cases.** See `README.md` ("What is not in Lean") and `CLAIM_MAP.tsv` (`NOT-FORMALIZED` rows) for a list of unformalized paper sub-cases and PDE transfers.

## Checks

1. `scripts/check.sh` verifies `FROZEN_STATEMENTS_SHA256SUMS`, runs the banned-construct and open-goal source scan (`scripts/audit.py --scan`), builds `GranularArching` and `RegistrySolution`, and runs `scripts/audit.py` to check `#print axioms` on all 63 mapped declarations in `CLAIM_MAP.tsv`.
2. `lake comparator` (standard and paranoid modes, with `leanchecker`, `nanoda`, and `con-ron`) verifies that `RegistrySolution` proves the exact 7 declarations stated in `RegistryChallenge.lean`.
3. `lake env lean PrintAxioms.lean` prints the full elaborated type and axiom dependencies of all 63 mapped declarations.

The comments above the compared theorems name their main hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

None of these mechanical checks decides whether a Lean statement matches the English text of the paper. For that, compare `RegistryChallenge.lean` and `GranularArching/Defs.lean` directly with version 1 of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE` in the top folder.
