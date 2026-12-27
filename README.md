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

**Partial Lean 4.37.1 formalization of version 2 of the paper.** Ten compared continuum statements from Proposition 2.1, Theorems 1–5, and Corollary 1.2 are stated in `lean/RegistryChallenge.lean` and proved in `lean/RegistrySolution.lean`, **all with explicit conditions** and no extra Lean axioms (`theorem_2B_no_self_locking_of_weak_free_patch`, `continuum_mobilized`, `continuum_silo`, `local_floor`, `continuum_cohesive`, `continuum_hopper_lower`, `continuum_hopper_upper`, `continuum_mound`, `continuum_boundary`, and `continuum_mound_cohesive`). For all 10 compared statements, `lake comparator` checked that the proofs match the stated Lean theorems and `nanoda` 0.4.32 checked the exported proofs.

Four steps of this paper's own argument remain assumed as explicit hypotheses in the ten compared statements at full paper generality:

1. **B1 — Chimney full-prism normal trace (`continuum_mobilized`):** When applied to the Section 7 chimney, the compared statement assumes an $L^1$ vector normal traction with weak row pairing on the entire prism (including both horizontal faces), whereas the paper specifies only an $L^1$ side trace, surcharge, and moments.
2. **B2 — Ambient full-face vector traction (`local_floor`):** Even when the top cap is empty, the compared floor statement assumes all three ambient vector traction components and their weak pairing near both full horizontal faces, whereas Sections 3 and 7 use only vertical floor load and cap surcharge.
3. **B3 — Inner eikonal boundary normal trace (`local_floor`):** For the piecewise $C^1$ regularity branch of Section 2.1, the compared floor statement still requires an integrable normal traction on the entire boundary of the inner eikonal solid as input rather than deriving it.
4. **B4 — Roof shear law or one-sided flux limit (`local_floor`):** The compared floor statement requires the caller to supply either the explicit roof shear inequality or an interior one-sided normal flux limit, whereas the paper treats the roof law as automatic for continuous or piecewise $C^1$ admissible fields.

The ten compared statements also take the integrable-density form of the weak normal trace (`HDivTraction`), the classical planar and spatial divergence theorems, the Lipschitz graph area formula, and the displayed boundary-measure splits as explicit typed inputs (along with the physical mound footprint and the Mohr–Coulomb friction angle range; footprint zero-extension and the Drucker–Prager angle range are proved separately in the library, as are vertical-only and regular finite-piece weakenings of B1–B4 under explicit geometric inputs). Lean does not prove these external analytic formulas (they are not formalized in Lean). Experimental data, numerical simulations, and unrestricted irregular domain decompositions are outside the formalization.

The [Lean README](lean/README.md) details all ten compared statements, all assumptions, the separate library modules, and omissions. The [claim map](lean/CLAIM_MAP.tsv), [additional inventory](lean/EXTENDED_CLAIMS.tsv), and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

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
- Earlier Lean 4 files listed in `NOTICE`: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (see `LICENSE-APACHE`).
- New Lean 4 additions and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE` and `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1.01/SHA256SUMS.txt) (33 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 04:10:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 04:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981640** (`2026-12-26 04:30:45 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (96 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 19:19:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981880** (`2026-12-27 19:25:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_silo_floor_load/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 04:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
