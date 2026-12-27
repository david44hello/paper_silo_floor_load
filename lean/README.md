<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda 0.4.32. Statements compared with Comparator.**

Partial Lean 4.37.1 formalization of version 2 of the paper. Ten compared three-dimensional continuum statements in `RegistryChallenge.lean` are proved in `RegistrySolution.lean`, **all with explicit conditions** and no extra Lean axioms (four steps of this paper's own proof remain assumed in the ten compared statements at full paper generality; all ten statements, all hypotheses, separate library weakenings, and omissions are listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the library compiles, and Lean's kernel checks every proof | passed |
| nanoda 0.4.32 | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 10 compared continuum theorems proved in `RegistrySolution.lean` match the 10 open goals stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_silo_floor_load/
<!-- LIVE-LINKS-END -->

# No Wall Is Rough Enough to Carry All the Dry Grain in a Silo: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_silo_floor_load) (version 2, Zenodo `10.5281/zenodo.25676016`). Copyright (C) Dave Goel 2026–now. The earlier files listed in `../NOTICE` retain their Apache 2.0 terms; all rights are reserved for the additions and documentation (see `../LICENSE`).

Theorem numbers as in version 2 of the paper.

External analytic inputs (not formalized in Lean): the ten compared statements take the integrable-density form of the weak normal trace (`HDivTraction`), the classical planar and spatial divergence formulas (`PlanarFlux`, `FluxGeometry`), the Lipschitz graph area formula, and the displayed boundary-measure splits as explicit typed inputs. Lean does not prove these external analytic formulas.

## What is assumed (four steps of this paper's own proof)

At full paper generality, four steps of this paper's own proof remain explicit hypotheses in the ten compared statements in [`RegistryChallenge.lean`](RegistryChallenge.lean):

1. **B1 — Chimney full-prism normal trace (`continuum_mobilized`):** For the optional Section 7 chimney, the compared statement requires an $L^1$ vector normal traction with weak row pairing on the entire prism (including both horizontal faces), whereas the paper specifies only an $L^1$ side trace, surcharge, and moments.
2. **B2 — Ambient full-face vector traction (`local_floor`):** Even when the top cap is empty, the compared floor statement requires all three ambient vector traction components and their weak pairing on an open neighborhood of both full horizontal faces, whereas Sections 3 and 7 use only vertical floor load and cap surcharge.
3. **B3 — Inner eikonal boundary normal trace (`local_floor`):** On the piecewise $C^1$ regularity branch of Section 2.1, the compared floor statement still takes an integrable normal traction on the entire boundary of the inner eikonal solid as input rather than deriving it.
4. **B4 — Roof shear law or one-sided flux limit (`local_floor`):** The compared floor statement asks the caller to supply either the explicit roof shear inequality or an interior one-sided normal flux limit, whereas the paper treats the roof law as automatic for continuous or piecewise $C^1$ admissible fields.

(Two further comparison restrictions are separately resolved in the proof library outside the ten compared statements: `Footprint.lean` extends mound pressure by zero from the physical footprint to a larger named base, and `DruckerPrager.lean` derives the open Mohr–Coulomb friction angle range `0 < φ < π/2` from the Drucker–Prager parameters. Separate library modules also prove weaker versions of B1–B4 under explicit regular finite-piece and vertical-only hypotheses, detailed in paragraphs (d)–(f) below.)

## The ten compared statements (all conditional)

The definitions in `RegistryChallenge/` are standalone and import only Mathlib and each other. [`RegistryChallenge.lean`](RegistryChallenge.lean) states ten open continuum goals, all conditional on explicit hypotheses, and [`RegistrySolution.lean`](RegistrySolution.lean) proves all ten from the `GranularArching/` library using only Lean's three standard axioms. Comparator verifies exact correspondence between `RegistryChallenge.lean` and `RegistrySolution.lean`; agreement with the paper is checked by separate statement reading.

1. **`theorem_2B_no_self_locking_of_weak_free_patch`** (Theorem 2B free patch, §4) — local weak equilibrium on a connected open cohesionless body with a traction-free patch and an exterior approach point (no mollification input).
2. **`continuum_mobilized`** (Theorems 2A and 5A, §§4 and 7) — cohesionless mobilized-slip exponential envelope on a column or smooth chimney, conditional on planar flux, boundary-area split, and full-prism weak normal trace (B1 for the chimney).
3. **`continuum_silo`** (Theorems 1A and 2B ceiling, §§3 and 4) — two-sided cohesionless exponential silo load bounds and rough-floor consequences in the raw or effective wall regime, conditional on weak normal trace and boundary-area split.
4. **`local_floor`** (Theorems 1B and 5A, §§3 and 7) — eikonal arching floor bound (and strict positivity under nonempty base, positive weight density, zero cohesion, and nonnegative cap load), conditional on ambient vector pairing near both full horizontal faces (B2), inner solid normal trace (B3), graph area formula, and roof shear law or one-sided flux limit (B4).
5. **`continuum_cohesive`** (Corollary 1.2, §3) — cohesive bulk and adhesive circular wall floor bound for positive wall coefficient in the subcritical angle range, conditional on weak normal trace and circular surface area split.
6. **`continuum_hopper_lower`** (Theorem 3(1), §5) — cohesionless converging conical hopper lower power-law bound including outlet friction and floor moment, conditional on weak normal trace, hopper boundary split, and wall contact hypotheses.
7. **`continuum_hopper_upper`** (Theorem 3(2), §5) — cohesionless mobilized-slip converging conical hopper upper power-law bound including frictional outlet under the margin condition, conditional on weak normal trace and hopper boundary split.
8. **`continuum_mound`** (Theorem 4(2)–(3), §6) — cohesionless sandpile basal second-moment bracket, geometric cap, strict hydrostatic exclusion, and positive basal friction lower bound on the physical mound footprint, conditional on weak normal trace and base/free-surface area split.
9. **`continuum_boundary`** (Proposition 2.1, §2) — cohesive weak traction transmission on flat and $C^2$ boundary patches, conditional on local sublevel data and the classical spatial divergence formula with matching outward normal.
10. **`continuum_mound_cohesive`** (Theorem 4(2) cohesive, §6) — cohesive sandpile basal second-moment bracket (and truncated bound under unilateral base contact) on the physical mound footprint, conditional on weak normal trace and base/free-surface area split.

## Detailed inputs, separate library weakenings, and omissions

The proofs use the following inputs.

(a) `HDivTraction` on a bounded open body requires finite Euclidean boundary area, square-integrable stress components and divergence, a surface-integrable traction and its scalar weak normal pairing. This is the integrable-density form of the normal trace in Section 2.1. The general existence theorem for traces in the Sobolev dual is outside this formalization. The library derives the vector balance, proves uniqueness and identifies the smooth normal by the divergence theorem. In the free-patch result (`theorem_2B_no_self_locking_of_weak_free_patch`), compactly supported weak tests meeting the boundary only in the patch suffice; there is no density condition elsewhere, and an exterior approach point supplies the geometry of a Lipschitz patch.

(b) The classical planar and spatial divergence formulas with outward normals are inputs through `PlanarFlux` and `FluxGeometry`. The graph area formula for Lipschitz graphs is a separate input. These are the background formulas used in Sections 2–4, with Evans and Gariepy and Girault and Raviart as references in the paper and library. No theorem in this formalization proves those general textbook results.

(c) In the ten compared statements the caller supplies each displayed boundary-measure split. These include both horizontal faces and the wall of a column or hopper, or the base and free surface of an actual mound. `SurfaceSplit.lean` proves the hopper split and wall geometry and the column split given a lateral product area formula. `LateralArea.lean` proves the product formula from perimeter arcs. `CircularArea.lean` derives the whole circular decomposition directly from the parametric area theorem. For a mound with positive height on its footprint, `Applications.lean` proves the base split. The two compared mound statements expect the physical footprint; `Footprint.lean` proves the extension by zero to a larger named base, including any unused annulus. The cohesive truncation uses unilateral contact. The silo support and corner bounds can be loose. A smooth wall is described by local twice continuously differentiable functions and the matching outward normal; general walls use the displayed contact law.

(d) The compared `continuum_mobilized` statement requires the weak normal on the column being tested, including both horizontal faces and the wall (B1 for the chimney). `Chimney.lean` derives the three-part disintegration and identifies the physical face loads separately in the library. The separate `weak_chimney_mobilized` theorem in `WeakChimney.lean` only needs the actions of the top and bottom traces on smooth lifts, an integrable wall traction and their combined weak pairing; it derives support positivity and compression in the smooth chimney branch. The friction and angle conditions in each estimate remain explicit. The Drucker–Prager parameter substitution is through `YieldField`, and the admissible range `0 < φ < π/2` of the resulting angle is proved separately in `DruckerPrager.lean`.

(e) The compared `local_floor` statement assumes finite boundary area and an integrable ambient vector traction on an open neighborhood of both full horizontal faces, with a weak normal pairing for each row, including the entire top even when the cap is empty (B2). The estimate itself uses only the vertical load on the floor and the surcharge on the cap; it requires agreement there with the prism, allowing other layers elsewhere, and never asks for a global exterior trace. For the smaller eikonal solid an integrable weak normal is required (B3). The caller supplies either the paper's explicit roof shear condition or a one-sided flux limit on the roof (B4). The geometric reduction and equality of physical and inner loads are proved. Strict positivity also requires a nonempty base, positive weight density, zero cohesion and nonnegative cap load. The separate smooth and piecewise smooth derivations in `RoofTrace.lean` and `Pieces.lean` use classical flux geometry, including the orientation of the roof. The finite partition case assumes smooth extensions of the pieces, matching interior divergence, a volume partition and one adjoining piece almost everywhere along the slope; the formalization does not derive those inputs from an unspecified notion of piecewise regularity.

(f) The extended library has two further versions of the roof result. `LocalPressure.lean` weakens B2 to vertical ambient pairing on the floor and strict cap (floor only when the cap has zero area at the specified depth), while retaining the inner eikonal normal (B3), roof trace (B4), and graph area inputs. `PartitionTrace.lean` constructs an integrable normal on a finite partition from distributional equilibrium, square-integrable force and classical flux geometry on the smooth pieces, and proves cancellation in the interior. `Adjacency.lean` derives unique adjacency from a half-density assumption on the whole boundary and each piece boundary. `PiecewiseFloor.lean` combines these results to produce the physical bound without prescribed roof stresses. The half-density property on the topological frontier is an explicit geometric input; [Chen, Torres and Ziemer, Theorem 2.8](https://www.math.purdue.edu/~torresm/pubs/Gauss-Green-theorem.pdf#page=10) describes this density on the reduced boundary, whereas for arbitrary open sets the two boundaries need not agree. The area formula, half-density where used, flux geometry, smooth extensions on each piece and orientation of the exterior normal remain explicit.

The other library results include planar examples, geometric evaluations, heterogeneous fields, sharpness, cylinder limits and apex screening. These are outside the ten-statement comparison, as are the experiments, conic-programming optima, and numerical discussion in the paper.

## Sources for the analytic inputs

The rowwise pairing is the scalar normal functional of [Guermond, Chapter 4, equation (4.12) and Theorem 4.15](https://people.tamu.edu/~guermond/M661_FALL_2023/chap04.pdf#page=6), with exponent two. That construction gives a dual trace; an integrable density where required is additional data. The planar and spatial flux formulas are the dimension two and three instances of [Reichel, Handout on the Divergence Theorem, G.1–2](https://wwwalt.math.kit.edu/iana2/lehre/boundeigprobs2010s/media/gauss.pdf#page=1) for the bounded Lipschitz domains of the paper. The formal predicates ask for the identities directly; no deduction of a Lipschitz boundary from mere bounded openness is used.

For graph area apply [the Lipschitz area formula, Theorem 1](https://web.math.ucsb.edu/~kcraig/math/260R_S26/The_Area_Formula_for_Lipschitz_Maps_Notes.pdf#page=2) to the injective map taking a horizontal point to that point together with its elevation. Restrict to the preimage of each Borel set to obtain the measure identity. Surface area uses the Euclidean metric with planar normalization. The vertical product formula for silo walls can be supplied directly; in `LateralArea.lean` the same injective area formula applied to the extrusion of disjoint unit-speed perimeter arcs proves the product formula. The comparison does not ask an arbitrary boundary measure to be Hausdorff measure by default.

## A concrete column

`ColumnExample.physical_concrete` uses a square of side and height one with unit density, gravity and top surcharge. Its pressure grows linearly with depth and the floor load is two. The wall coefficient is two; its effective value is one third, which passes the corner condition where the raw coefficient fails (`ColumnExample.physical_family` and `ColumnExample.raw_corner_fails` state the wall-friction inequality and corner comparisons; `ColumnExample.physical_concrete` extracts the concrete pressure and floor-load conclusions). The physical example takes the graph area formula, and the balance-only example `ColumnExample.concrete` needs no geometric formula as input. Neither example certifies all parameter regimes.

## Reproducing the checks

From this directory with Lean 4.37.1 and the pinned Mathlib packages available, run

```sh
./scripts/check.sh --test
./scripts/check.sh
python3 -B scripts/audit_extension.py --test
python3 -B scripts/audit_extension.py
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The comparison has exactly ten open goals in `RegistryChallenge.lean`, each supplied by a proof of the same name in `RegistrySolution.lean`. The library contains no `sorry` or custom axioms.

The [claim map](CLAIM_MAP.tsv) covers numbered results by topic and identifies the ten-statement comparison subset; `PROVED-GIVEN` rows display conditional deductions. The [additional inventory](EXTENDED_CLAIMS.tsv) is a source index of named theorems, lemmas, definitions, abbreviations and structures in the additional modules; its count is not a count of independent results in the paper, and the two audits overlap. The [reading guide](WHAT_TO_READ.md) lists the entry points.

The screening estimates use eventual bounds for every positive tolerance. The real-valued limsup versions include coboundedness for signed quantities; `ApexLimits.lean` also proves both extended-real inequalities without such a lower bound. The variable-coefficient roof estimate uses either an explicit bound on the pressure shift on the surface or a one-sided flux trace after taking the essential bound in the volume; no change of a volume representative alone fixes boundary values. The comments on subsidiary results summarize their purpose; the Lean statements specify the exact hypotheses and quantifiers.
