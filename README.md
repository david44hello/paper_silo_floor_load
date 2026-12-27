# No Wall Is Rough Enough to Carry All the Dry Grain in a Silo

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/PTGHZ.MGFZJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25676016  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25646480

## Abstract

Classical theories of how dry grains load their container, from Janssen's silo formula of 1895 to Terzaghi's trapdoor, Walker's hopper, and the sandpile models of the 1990s, add a closure assumption to the equations of equilibrium, such as a constant ratio of horizontal to vertical stress. We prove closed-form three-dimensional bounds that need no such assumption. They use only equilibrium, the pointwise Mohr–Coulomb yield condition with internal friction angle φ, and Coulomb friction at the boundary, and they hold for every construction history. In a cohesionless circular silo of radius R and height at least R cot φ, every piecewise continuously differentiable admissible stress field puts a load of at least (1/3)πρgR³ cot φ on the floor, the weight of a cone of grain, however rough the wall. Hence the classical passive Janssen saturation load cannot occur when the wall friction coefficient exceeds 3 tan φ / (2K_p), where K_p = (1 + sin φ)/(1 − sin φ); this threshold is 0.289 at φ = 30°. A positive lower bound of the same kind holds for every Lipschitz cross-section and every height. When cohesionless grains slip downward along the whole wall and the top carries no shear moment, the load on a smooth floor lies below an exponentially saturating envelope of Janssen's form, for every bounded Lipschitz cross-section. Without a body force, a cohesionless body in a connected bounded Lipschitz domain with a traction-free boundary patch carries no stress at all, whatever φ and the boundary friction; it cannot lock itself. For conical hoppers we prove two-sided power-law bounds on the outlet load under explicit conditions on the angles, the outlet friction, and the top shear moment; the upper bound assumes mobilized slip. For every cohesionless sandpile on a flat base we bound the second moment of the basal pressure from both sides, and the lower bound excludes a hydrostatic pressure profile. The bounds extend to trapdoors of arbitrary Lipschitz shape, Drucker–Prager materials, and heterogeneous media. We compare them with conic-programming optima, discrete-element simulations, and the measurements of Janssen (1895), Bertho et al. (2003), and Vanel et al. (1999).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_silo_floor_load/tree/main/lean

Theorems 1–5 are partly formalized in Lean 4. Seven headline three-dimensional continuum virial and moment bounds from Theorems 1–4 (`theorem_1A_virial_floor`, `theorem_2A_mobilized_envelope`, `theorem_2B_reverse_janssen`, `theorem_3_1_hopper_lower`, `theorem_3_2_hopper_upper`, `theorem_4_2_sandpile_bracket`, and `theorem_4_3_sandpile_base_friction`) are proved conditional on the weak Gauss–Green balance predicate (`SatisfiesGaussGreen`, cited from Evans–Gariepy and Girault–Raviart), interior Mohr–Coulomb admissibility a.e., boundary laws, integrability hypotheses, and a few explicit steps of this paper's own proof (`H_sup > 0` in Theorem 2A, rotated wall-frame traction relations in Theorems 3(1)–3(2), nonnegative basal pressure in Theorem 4(3), and chimney compression in Theorem 5A). These external inputs and omitted steps are assumed as explicit hypotheses and are not formalized in Lean. Across the full library, 63 declarations are audited (48 without the three continuum predicates and 15 conditional on one of them); standalone eikonal and mollification PDE derivations and several corollaries are not in Lean.

For the 7 compared statements in `RegistryChallenge.lean`, `lake comparator` checked that the proofs match the stated Lean theorems, and `nanoda` 0.4.32 checked the exported proofs.

The [Lean README](lean/README.md) lists all hypotheses, omitted steps, and principal omissions. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) lead to the individual declarations.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_silo_floor_load/

## Contents

- `paper/silo_floor_load_v2.pdf`: the paper (v2, 29 pages).
- `paper/silo_floor_load_v2.tex`: its LaTeX source.
- `paper/figures/fig1_silo_regime_map.pdf, paper/figures/fig2_janssen_1895_and_dem.pdf, paper/figures/fig3_sandpile_vanel_and_wedge.pdf, paper/figures/fig4_hopper_and_trapdoor.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1.01/SHA256SUMS.txt) (33 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 04:10:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 04:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981640** (`2026-12-26 04:30:45 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 04:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
