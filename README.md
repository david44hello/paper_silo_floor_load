# No Wall Is Rough Enough to Carry All the Dry Grain in a Silo

Lean 4 formalization of the main continuum stress bounds of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25646480](https://doi.org/10.5281/zenodo.25646480)), with the numbering of version 1.

The paper establishes three-dimensional continuum stress bounds for static dry granular media obeying the Mohr-Coulomb or Drucker-Prager yield criterion across silos, converging conical hoppers, sandpiles, and trapdoors, including a universal refutation of the passive Janssen asymptote above a critical wall friction and an absence-of-self-locking theorem.

## What is in this repository

- `lean/GranularArching/`: Lean 4 library auditing 63 declarations in `CLAIM_MAP.tsv` with zero custom Lean axioms, including the 7 compared 3D continuum virial and moment theorems (Theorems 1A, 2A, 2B ceiling, 3(1), 3(2), 4(2), and 4(3), each given `SatisfiesGaussGreen` and interior Mohr-Coulomb admissibility a.e.), plus 56 additional audited library declarations (Lemmas 1 to 5, eikonal arching bounds, conditional interior-ball uniqueness, cylindrical limits for `0 < tan delta_w < cot phi`, pointwise Drucker-Prager and heterogeneous cone results, geometric integrals, and 5 supporting concrete witnesses including a 3D unit-cube zero-body-force proof of `SatisfiesGaussGreen` from Mathlib Fubini and FTC). Theorems 1 to 5 are partly formalized; see `lean/README.md` for all hypotheses and omissions.
- `lean/RegistryChallenge.lean` and `lean/RegistrySolution.lean`: self-contained statement file (7 headline compared continuum theorems, importing Mathlib only) and solution module for independent verification with Comparator and nanoda.
- [`lean/README.md`](lean/README.md): full verification banner, theorem list, explicit assumptions, and what is not in Lean.
- [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md): reading guide for definitions, proof structure, and checks.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
