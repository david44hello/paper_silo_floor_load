-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical Definitions for Exact 3D Continuum Granular Arching Bounds (S078)

All canonical definitions used by the formal statements of the five main theorems,
two corollaries, five foundational lemmas, and boundary-trace proposition live in this
single module. Every continuum object is defined on Mathlib's real `Fin 3 → ℝ`,
`Matrix (Fin 3) (Fin 3) ℝ`, `fderiv`, and `MeasureTheory.volume` types.

External textbook inputs (`[OT-1]` Gauss--Green / `H(div)` integration by parts,
`[OT-4]` Rademacher / eikonal graph area and normal representation, and
`[OT-5]` nonnegative spatial mollification preserving closed convex cones) appear
exclusively as explicit typed hypotheses, never as postulates.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-! ## 1. Vectors, Symmetric 3×3 Stress Tensors, and Plane Tractions -/

/-- Three-dimensional Euclidean coordinate vector `(x, y, z)`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Two-dimensional horizontal coordinate vector `(x, y)`. -/
abbrev Vec2 := Fin 2 → ℝ

/-- Three-dimensional real stress tensor matrix. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Standard unit vector along `x`. -/
def eX : Vec3 := ![1, 0, 0]

/-- Standard unit vector along `y`. -/
def eY : Vec3 := ![0, 1, 0]

/-- Standard unit vector along `z`. -/
def eZ : Vec3 := ![0, 0, 1]

/-- Horizontal projection `(x, y, z) ↦ (x, y)`. -/
def horiz (x : Vec3) : Vec2 := ![x 0, x 1]

/-- Combine horizontal coordinates `p = (x, y)` and vertical coordinate `z`. -/
def mkVec3 (p : Vec2) (z : ℝ) : Vec3 := ![p 0, p 1, z]

/-- Embed a horizontal 2D vector into 3D with zero vertical component. -/
def horizVec3 (p : Vec2) : Vec3 := ![p 0, p 1, 0]

/-- Squared Euclidean norm in `ℝ³`. -/
def vec3NormSq (v : Vec3) : ℝ := dotProduct v v

/-- Euclidean norm in `ℝ³`. -/
def vec3Norm (v : Vec3) : ℝ := Real.sqrt (vec3NormSq v)

/-- Squared Euclidean norm in `ℝ²`. -/
def vec2NormSq (v : Vec2) : ℝ := dotProduct v v

/-- Euclidean norm in `ℝ²`. -/
def vec2Norm (v : Vec2) : ℝ := Real.sqrt (vec2NormSq v)

/-- Frobenius inner product `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frobInner (A B : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F²`. -/
def frobNormSq (A : Mat3) : ℝ := frobInner A A

/-- Normal compression component `σ_nn = n · (σ n)` on a plane with normal `n`. -/
def normalStress (σ : Mat3) (n : Vec3) : ℝ := dotProduct n (σ.mulVec n)

/-- Tangential shear traction vector `τ_n = σ n - σ_nn n` on a plane with unit normal `n`. -/
def shearTraction (σ : Mat3) (n : Vec3) : Vec3 := σ.mulVec n - normalStress σ n • n

/-- Horizontal-vertical shear vector `σ_{⊥z} = (σ_{xz}, σ_{yz})`. -/
def horizShear (σ : Mat3) : Vec2 := ![σ 0 2, σ 1 2]

/-- Orthonormal frame `(e₁, e₂, e₃)` in `ℝ³`. -/
def IsOrthonormalFrame3 (e₁ e₂ e₃ : Vec3) : Prop :=
  vec3NormSq e₁ = 1 ∧ vec3NormSq e₂ = 1 ∧ vec3NormSq e₃ = 1 ∧
  dotProduct e₁ e₂ = 0 ∧ dotProduct e₁ e₃ = 0 ∧ dotProduct e₂ e₃ = 0

/-! ## 2. Yield Constants, Mohr--Coulomb Cone, and Drucker--Prager Cone -/

/-- Passive Rankine earth-pressure coefficient `K_p(φ) = (1 + sin φ) / (1 - sin φ)`. -/
def K_p (φ : ℝ) : ℝ := (1 + Real.sin φ) / (1 - Real.sin φ)

/-- Active Rankine earth-pressure coefficient `K_a(φ) = (1 - sin φ) / (1 + sin φ)`. -/
def K_a (φ : ℝ) : ℝ := (1 - Real.sin φ) / (1 + Real.sin φ)

/-- Cohesionless 3D Mohr--Coulomb cone `C_MC(φ, 0)`: symmetric positive semidefinite
`3 × 3` matrices satisfying `λ_max ≤ K_p(φ) λ_min`. -/
def InMohrCoulombZero (φ : ℝ) (σ : Mat3) : Prop :=
  ∃ hσ : σ.IsHermitian,
    (∀ i : Fin 3, 0 ≤ hσ.eigenvalues i) ∧
    (∀ i j : Fin 3, hσ.eigenvalues i ≤ K_p φ * hσ.eigenvalues j)

/-- Cohesive-frictional 3D Mohr--Coulomb cone `C_MC(φ, c)`:
`σ + (c cot φ) I ∈ C_MC(φ, 0)` (reduces identically to `InMohrCoulombZero` when `c = 0`). -/
def InMohrCoulomb (φ c : ℝ) (σ : Mat3) : Prop :=
  InMohrCoulombZero φ (σ + (c / Real.tan φ) • (1 : Mat3))

/-- First stress invariant `I₁(σ) = Tr(σ)`. -/
def I1 (σ : Mat3) : ℝ := σ.trace

/-- Deviatoric stress tensor `s = σ - (I₁(σ)/3) I`. -/
def devStress (σ : Mat3) : Mat3 := σ - (I1 σ / 3) • (1 : Mat3)

/-- Second deviatoric invariant `J₂(σ) = (1/2) ‖s‖_F²`. -/
def J2 (σ : Mat3) : ℝ := (1 / 2 : ℝ) * frobNormSq (devStress σ)

/-- Circular 3D Drucker--Prager yield cone `C_DP(α_DP, k_DP)`. -/
def InDruckerPrager (αDP kDP : ℝ) (σ : Mat3) : Prop :=
  σ.IsHermitian ∧
  Real.sqrt (J2 σ) ≤ αDP * I1 σ + kDP ∧
  0 ≤ I1 σ + kDP / αDP

/-- Equivalent Mohr--Coulomb sine `sin φ_DP = 3 α_DP / √(1 - 3 α_DP²)`. -/
def sinPhiDP (αDP : ℝ) : ℝ := 3 * αDP / Real.sqrt (1 - 3 * αDP ^ 2)

/-- Equivalent Mohr--Coulomb friction angle `φ_DP = arcsin(sin φ_DP)`. -/
def phiDP (αDP : ℝ) : ℝ := Real.arcsin (sinPhiDP αDP)

/-- Equivalent Mohr--Coulomb cohesion `c_DP = k_DP / √(1 - 12 α_DP²)`. -/
def cDP (αDP kDP : ℝ) : ℝ := kDP / Real.sqrt (1 - 12 * αDP ^ 2)

/-! ## 3. Closed-Form Cone Thresholds, Hopper Exponents, and Envelopes -/

/-- Symmetric test-matrix family `A(K, ξ)` from Lemma 3. -/
def A_mat (K ξ : ℝ) : Mat3 := !![1, 0, ξ; 0, 1, 0; ξ, 0, -2 * K]

/-- Closed-form upper cone threshold `K_+(φ, η)` from Eq. (eq:K_plus). -/
def K_plus (φ η : ℝ) : ℝ :=
  (2 + Real.sin φ + Real.sin φ ^ 2 +
    Real.sin φ * Real.sqrt ((3 + Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 + Real.sin φ))) /
  (2 * (Real.cos φ ^ 2 - η ^ 2 * Real.sin φ ^ 2))

/-- Closed-form lower cone threshold `K_-(φ, η)` from Eq. (eq:K_minus), valid for all `η ≥ 0`. -/
def K_minus (φ η : ℝ) : ℝ :=
  2 * (1 - Real.sin φ) /
  (2 - Real.sin φ + Real.sin φ ^ 2 +
    Real.sin φ * Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)))

/-- Critical wall friction threshold `μ_w^{crit}(φ) = 3 tan φ / (2 K_p(φ))` from Corollary 1.1. -/
def muCrit (φ : ℝ) : ℝ := 3 * Real.tan φ / (2 * K_p φ)

/-- Continuous extension of `(1 - e^{-α H}) / α` (equals `H` at `α = 0`). -/
def expQuot (α H : ℝ) : ℝ := if α = 0 then H else (1 - Real.exp (-α * H)) / α

/-- Continuous extension of `(e^{+α H} - 1) / α` (equals `H` at `α = 0`). -/
def expQuotPos (α H : ℝ) : ℝ := if α = 0 then H else (Real.exp (α * H) - 1) / α

/-- Hopper self-weight screening factor `Φ_m(u)` from Theorem 3. -/
def Phi_m (m u : ℝ) : ℝ := if m = 3 then Real.log (1 / u) else (1 - u ^ (m - 3)) / (m - 3)

/-- Effective conical hopper wall parameter `μ_h = tan(α + δ_w)`. -/
def muHop (α δw : ℝ) : ℝ := Real.tan (α + δw)

/-- Larger root `K_hop^+(φ, α, δ_w)` of Eq. (eq:Khop_plus) in Theorem 3(1). -/
def K_hop_plus (φ α δw : ℝ) : ℝ :=
  let μh := muHop α δw
  let a := Real.cos φ ^ 2 - μh ^ 2 * Real.sin φ ^ 2
  let b := 2 + Real.sin φ + Real.sin φ ^ 2 + μh * Real.tan α * Real.sin φ ^ 2
  let c := 1 + Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2
  (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

/-- Rationalized root `K_hop^-(φ, α, δ_w) ∈ (0, 1 - ½ sin φ)` of Eq. (eq:Khop_minus) in Theorem 3(2). -/
def K_hop_minus (φ α δw : ℝ) : ℝ :=
  let μh := muHop α δw
  let a := Real.cos φ ^ 2 - μh ^ 2 * Real.sin φ ^ 2
  let b := 2 - Real.sin φ + Real.sin φ ^ 2 + μh * Real.tan α * Real.sin φ ^ 2
  let c := 1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2
  (2 * c) / (b + Real.sqrt (b ^ 2 - 4 * a * c))

/-- Lower hopper screening exponent `m_+ = 2 μ_h K_hop^+ / tan α`. -/
def mHopPlus (φ α δw : ℝ) : ℝ := 2 * muHop α δw * K_hop_plus φ α δw / Real.tan α

/-- Upper hopper screening exponent `m_- = 2 μ_h K_hop^- / tan α`. -/
def mHopMinus (φ α δw : ℝ) : ℝ := 2 * muHop α δw * K_hop_minus φ α δw / Real.tan α

/-! ## 4. Continuum Calculus, Domains, Boundary Measures, and Textbook Inputs -/

/-- Jacobian matrix `(∇v)_{ij}(x) = ∂_j v_i(x)` of a 3D vector field `v : ℝ³ → ℝ³`. -/
def gradVec (v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  fun i j => fderiv ℝ (fun y => v y i) x (Pi.single j 1)

/-- Weak `H(div)` Gauss--Green integration-by-parts balance identity on a domain
`Ω ⊂ ℝ³` for a supplied stress field `σ`, body force `divσ`, boundary traction `t_n`,
and boundary measure `μBdy`, tested against any `C¹` vector field `v` on an open
neighborhood `U ⊇ closure Ω` (background references: Evans--Gariepy §5.8;
Girault--Raviart Ch. I §2.2 Thm 2.5). -/
def SatisfiesGaussGreen
    (Ω : Set Vec3) (μBdy : Measure Vec3)
    (σ : Vec3 → Mat3) (divσ t_n : Vec3 → Vec3) : Prop :=
  ∀ (U : Set Vec3) (v : Vec3 → Vec3),
    IsOpen U → closure Ω ⊆ U → ContDiffOn ℝ 1 v U →
    IntegrableOn (fun x => dotProduct (v x) (divσ x)) Ω volume →
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) Ω volume →
    Integrable (fun x => dotProduct (v x) (t_n x)) μBdy →
    (∫ x in Ω, dotProduct (v x) (divσ x)) +
      (∫ x in Ω, frobInner (gradVec v x) (σ x)) =
      ∫ x, dotProduct (v x) (t_n x) ∂μBdy

/-- Vertical silo domain `Ω = D × (0, H)`. -/
def siloDomain (D : Set Vec2) (H : ℝ) : Set Vec3 :=
  {x | horiz x ∈ D ∧ 0 < x 2 ∧ x 2 < H}

/-- 2D area measure pushed onto the silo top surface `D × {0}`. -/
def siloTopMeasure (D : Set Vec2) : Measure Vec3 :=
  (volume.restrict D).map (fun p => mkVec3 p 0)

/-- 2D area measure pushed onto the silo floor `D × {H}`. -/
def siloBotMeasure (D : Set Vec2) (H : ℝ) : Measure Vec3 :=
  (volume.restrict D).map (fun p => mkVec3 p H)

/-- Lateral wall surface measure `μ_perim × dz` pushed onto `∂D × (0, H)`. -/
def siloWallMeasure (μ_perim : Measure Vec2) (H : ℝ) : Measure Vec3 :=
  (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))).map (fun pz => mkVec3 pz.1 pz.2)

/-- Combined boundary surface measure on `∂(D × (0, H))`. -/
def siloBoundaryMeasure (D : Set Vec2) (μ_perim : Measure Vec2) (H : ℝ) : Measure Vec3 :=
  siloTopMeasure D + siloBotMeasure D H + siloWallMeasure μ_perim H

/-- Total bottom vertical load `F(H) = ∫_D t_n(p, H)_z dA` on the silo/hopper/trapdoor floor. -/
def bottomForce (D : Set Vec2) (H : ℝ) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, t_n (mkVec3 p H) 2

/-- Total top vertical surcharge `Q₀ = ∫_D (-t_n(p, 0)_z) dA` (outward top normal is `-e_z`). -/
def topSurcharge (D : Set Vec2) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, -(t_n (mkVec3 p 0) 2)

/-- Bottom horizontal shear moment `M(H) = ∫_D (p · t_{n,⊥}(p, H)) dA`. -/
def bottomMoment (D : Set Vec2) (H : ℝ) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, dotProduct p (horiz (t_n (mkVec3 p H)))

/-- Top horizontal shear moment `M(0) = ∫_D (-(p · t_{n,⊥}(p, 0))) dA`. -/
def topMoment (D : Set Vec2) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, -(dotProduct p (horiz (t_n (mkVec3 p 0))))

/-- Horizontal unit tangent `t = (-n_y, n_x)` orthogonal to horizontal unit normal `n`. -/
def horizTangent (n : Vec2) : Vec2 := ![-(n 1), n 0]

/-- Euclidean (`ℓ²`) distance to the boundary `∂D` of a cross-section `D ⊂ ℝ²`. -/
def distBoundary (D : Set Vec2) (p : Vec2) : ℝ :=
  Metric.infDist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))
    ((WithLp.toLp 2 : Vec2 → EuclideanSpace ℝ (Fin 2)) '' frontier D)

/-- Eikonal roof height `h_E(x_⊥) = min(H, d_{∂D}(x_⊥) cot φ)`. -/
def eikonalHeight (D : Set Vec2) (H φ : ℝ) (p : Vec2) : ℝ :=
  min H (distBoundary D p / Real.tan φ)

/-- Interior eikonal solid `K_E = {(x_⊥, z) ∈ D × (0, H) : H - h_E(x_⊥) < z < H}`. -/
def eikonalSolid (D : Set Vec2) (H φ : ℝ) : Set Vec3 :=
  {x | horiz x ∈ D ∧ H - eikonalHeight D H φ (horiz x) < x 2 ∧ x 2 < H}

/-- Sloping-roof projection `D_roof = {x_⊥ ∈ D : d_{∂D}(x_⊥) < H tan φ}`. -/
def eikonalRoofProj (D : Set Vec2) (H φ : ℝ) : Set Vec2 :=
  {p ∈ D | distBoundary D p < H * Real.tan φ}

/-- Flat top-cap projection `D_cap = D \ D_roof`. -/
def eikonalCapProj (D : Set Vec2) (H φ : ℝ) : Set Vec2 :=
  D \ eikonalRoofProj D H φ

/-- Outward unit normal on the sloping eikonal roof given unit horizontal vector `g`. -/
def eikonalRoofNormal (φ : ℝ) (g : Vec2) : Vec3 :=
  ![-(Real.cos φ) * g 0, -(Real.cos φ) * g 1, -(Real.sin φ)]

/-- Projected roof surface measure `(1 / sin φ) dA` pushed onto the eikonal roof graph
`{(p, H - d_{∂D}(p) cot φ) : p ∈ D_roof}`. -/
def eikonalRoofMeasure (D : Set Vec2) (H φ : ℝ) : Measure Vec3 :=
  ((ENNReal.ofReal (1 / Real.sin φ)) • volume.restrict (eikonalRoofProj D H φ)).map
    (fun p => mkVec3 p (H - distBoundary D p / Real.tan φ))

/-- Combined boundary measure on `∂K_E` (bottom `D × {H}`, top cap `D_cap × {0}`, eikonal roof). -/
def eikonalBoundaryMeasure (D : Set Vec2) (H φ : ℝ) : Measure Vec3 :=
  siloBotMeasure D H +
    (volume.restrict (eikonalCapProj D H φ)).map (fun p => mkVec3 p 0) +
    eikonalRoofMeasure D H φ

/-- Eikonal roof balance and traction-representation predicate on `eikonalSolid D H φ`:
assumes `SatisfiesGaussGreen` with `eikonalBoundaryMeasure D H φ` together with a unit
horizontal vector field `g` a.e. on `eikonalRoofProj D H φ` obeying the roof-trace
Mohr--Coulomb inequality (background references: Evans--Gariepy §§3.1.2, 3.3;
Delfour--Zolésio Ch. 7 Thm 3.1). -/
def HasEikonalRoofRepresentation
    (D : Set Vec2) (H φ c : ℝ) (σ : Vec3 → Mat3) (divσ t_n : Vec3 → Vec3) : Prop :=
  SatisfiesGaussGreen (eikonalSolid D H φ) (eikonalBoundaryMeasure D H φ) σ divσ t_n ∧
  ∃ g : Vec2 → Vec2,
    ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φ),
      vec2NormSq (g p) = 1 ∧
      (-c / Real.tan φ ≤ dotProduct (eikonalRoofNormal φ (g p))
        (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ)))) ∧
      vec3Norm (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ)) -
        dotProduct (eikonalRoofNormal φ (g p))
          (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ))) •
          eikonalRoofNormal φ (g p)) ≤
        dotProduct (eikonalRoofNormal φ (g p))
          (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ))) * Real.tan φ + c

/-- Converging conical hopper cross-section radius `R(z) = (Z₀ - z) tan α`. -/
def hopperRadius (Z0 α z : ℝ) : ℝ := (Z0 - z) * Real.tan α

/-- Open 2D disk of radius `R` centered at the origin. -/
def disk2 (R : ℝ) : Set Vec2 := {p | vec2NormSq p < R ^ 2}

/-- Converging axisymmetric circular conical hopper domain `Ω`. -/
def hopperDomain (Z0 H α : ℝ) : Set Vec3 :=
  {x | 0 < x 2 ∧ x 2 < H ∧ vec2NormSq (horiz x) < (hopperRadius Z0 α (x 2)) ^ 2}

/-- Sandpile mound domain `Ω = {(p, z) : p ∈ B, 0 < z < h(p)}` (`z` upward from base `B`). -/
def moundDomain (B : Set Vec2) (h : Vec2 → ℝ) : Set Vec3 :=
  {x | horiz x ∈ B ∧ 0 < x 2 ∧ x 2 < h (horiz x)}

/-- 2D area measure pushed onto the sandpile base `B × {0}`. -/
def moundBaseMeasure (B : Set Vec2) : Measure Vec3 :=
  (volume.restrict B).map (fun p => mkVec3 p 0)

/-- Closed Euclidean ball in `ℝ³`. -/
def closedBall3 (x₀ : Vec3) (R : ℝ) : Set Vec3 := {x | vec3NormSq (x - x₀) ≤ R ^ 2}

/-- Open Euclidean ball in `ℝ³`. -/
def openBall3 (x₀ : Vec3) (R : ℝ) : Set Vec3 := {x | vec3NormSq (x - x₀) < R ^ 2}

/-- Cone-preserving mollification predicate on `Ωtilde`: assumes existence of a sequence
`σSeq` in `C_MC(φ, 0)` vanishing on `B_{r₀/2}(x₀)`, satisfying zero-divergence Gauss--Green
and spherical-shell differentiation on concentric balls `B_r(x₀)` (`0 < r ≤ R`), with
ball-trace integrals converging to `∫_{B_R(x₀)} Tr(σtilde)` (background reference:
Evans PDE Appendix C.5 Thm 7). -/
def HasConePreservingMollification
    (Ωtilde : Set Vec3) (φ : ℝ) (σtilde : Vec3 → Mat3) : Prop :=
  ∀ (x₀ : Vec3) (r₀ R : ℝ),
    0 < r₀ → r₀ < R → closedBall3 x₀ R ⊆ Ωtilde →
    (∀ᵐ x ∂volume.restrict (openBall3 x₀ r₀), σtilde x = 0) →
    ∃ (σSeq : ℕ → Vec3 → Mat3) (μSph : ℝ → Measure Vec3),
      (∀ k, ∀ x ∈ closedBall3 x₀ R, InMohrCoulombZero φ (σSeq k x)) ∧
      (∀ k, ∀ x ∈ openBall3 x₀ (r₀ / 2), σSeq k x = 0) ∧
      (∀ k r, 0 < r → r ≤ R →
        SatisfiesGaussGreen (openBall3 x₀ r) (μSph r) (σSeq k) (fun _ => 0)
          (fun x => (σSeq k x).mulVec ((1 / r) • (x - x₀)))) ∧
      (∀ k r, 0 < r → r ≤ R →
        HasDerivAt (fun s => ∫ x in openBall3 x₀ s, (σSeq k x).trace)
          (∫ x, (σSeq k x).trace ∂(μSph r)) r) ∧
      (∀ k r, 0 < r → r ≤ R →
        IntegrableOn (fun x => (σSeq k x).trace) (openBall3 x₀ r) volume ∧
        Integrable (fun x => (σSeq k x).trace) (μSph r) ∧
        Integrable (fun x => dotProduct (x - x₀)
          ((σSeq k x).mulVec ((1 / r) • (x - x₀)))) (μSph r) ∧
        (∀ᵐ x ∂μSph r, vec3NormSq ((1 / r) • (x - x₀)) = 1)) ∧
      Tendsto (fun k => ∫ x in openBall3 x₀ R, (σSeq k x).trace) atTop
        (𝓝 (∫ x in openBall3 x₀ R, (σtilde x).trace))

end GranularArching
