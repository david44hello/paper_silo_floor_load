-- Copyright (C) Dave Goel 2026--now. All rights reserved.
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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Rademacher

/-! # Continuum load bounds with the weak normal and Euclidean area -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

abbrev Vec3 := Fin 3 → ℝ

abbrev Vec2 := Fin 2 → ℝ

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def eX : Vec3 := ![1, 0, 0]

def eY : Vec3 := ![0, 1, 0]

def eZ : Vec3 := ![0, 0, 1]

def horiz (x : Vec3) : Vec2 := ![x 0, x 1]

def mkVec3 (p : Vec2) (z : ℝ) : Vec3 := ![p 0, p 1, z]

def horizVec3 (p : Vec2) : Vec3 := ![p 0, p 1, 0]

def vec3NormSq (v : Vec3) : ℝ := dotProduct v v

def vec3Norm (v : Vec3) : ℝ := Real.sqrt (vec3NormSq v)

def vec2NormSq (v : Vec2) : ℝ := dotProduct v v

def vec2Norm (v : Vec2) : ℝ := Real.sqrt (vec2NormSq v)

def frobInner (A B : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

def frobNormSq (A : Mat3) : ℝ := frobInner A A

def normalStress (σ : Mat3) (n : Vec3) : ℝ := dotProduct n (σ.mulVec n)

def shearTraction (σ : Mat3) (n : Vec3) : Vec3 := σ.mulVec n - normalStress σ n • n

def horizShear (σ : Mat3) : Vec2 := ![σ 0 2, σ 1 2]

def IsOrthonormalFrame3 (e₁ e₂ e₃ : Vec3) : Prop :=
  vec3NormSq e₁ = 1 ∧ vec3NormSq e₂ = 1 ∧ vec3NormSq e₃ = 1 ∧
  dotProduct e₁ e₂ = 0 ∧ dotProduct e₁ e₃ = 0 ∧ dotProduct e₂ e₃ = 0

def K_p (φ : ℝ) : ℝ := (1 + Real.sin φ) / (1 - Real.sin φ)

def K_a (φ : ℝ) : ℝ := (1 - Real.sin φ) / (1 + Real.sin φ)

def InMohrCoulombZero (φ : ℝ) (σ : Mat3) : Prop :=
  ∃ hσ : σ.IsHermitian,
    (∀ i : Fin 3, 0 ≤ hσ.eigenvalues i) ∧
    (∀ i j : Fin 3, hσ.eigenvalues i ≤ K_p φ * hσ.eigenvalues j)

def InMohrCoulomb (φ c : ℝ) (σ : Mat3) : Prop :=
  InMohrCoulombZero φ (σ + (c / Real.tan φ) • (1 : Mat3))

def I1 (σ : Mat3) : ℝ := σ.trace

def devStress (σ : Mat3) : Mat3 := σ - (I1 σ / 3) • (1 : Mat3)

def J2 (σ : Mat3) : ℝ := (1 / 2 : ℝ) * frobNormSq (devStress σ)

def InDruckerPrager (αDP kDP : ℝ) (σ : Mat3) : Prop :=
  σ.IsHermitian ∧
  Real.sqrt (J2 σ) ≤ αDP * I1 σ + kDP ∧
  0 ≤ I1 σ + kDP / αDP

def sinPhiDP (αDP : ℝ) : ℝ := 3 * αDP / Real.sqrt (1 - 3 * αDP ^ 2)

def phiDP (αDP : ℝ) : ℝ := Real.arcsin (sinPhiDP αDP)

def cDP (αDP kDP : ℝ) : ℝ := kDP / Real.sqrt (1 - 12 * αDP ^ 2)

def A_mat (K ξ : ℝ) : Mat3 := !![1, 0, ξ; 0, 1, 0; ξ, 0, -2 * K]

def K_plus (φ η : ℝ) : ℝ :=
  (2 + Real.sin φ + Real.sin φ ^ 2 +
    Real.sin φ * Real.sqrt ((3 + Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 + Real.sin φ))) /
  (2 * (Real.cos φ ^ 2 - η ^ 2 * Real.sin φ ^ 2))

def K_minus (φ η : ℝ) : ℝ :=
  2 * (1 - Real.sin φ) /
  (2 - Real.sin φ + Real.sin φ ^ 2 +
    Real.sin φ * Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)))

def muCrit (φ : ℝ) : ℝ := 3 * Real.tan φ / (2 * K_p φ)

def expQuot (α H : ℝ) : ℝ := if α = 0 then H else (1 - Real.exp (-α * H)) / α

def expQuotPos (α H : ℝ) : ℝ := if α = 0 then H else (Real.exp (α * H) - 1) / α

def Phi_m (m u : ℝ) : ℝ := if m = 3 then Real.log (1 / u) else (1 - u ^ (m - 3)) / (m - 3)

def muHop (α δw : ℝ) : ℝ := Real.tan (α + δw)

def K_hop_plus (φ α δw : ℝ) : ℝ :=
  let μh := muHop α δw
  let a := Real.cos φ ^ 2 - μh ^ 2 * Real.sin φ ^ 2
  let b := 2 + Real.sin φ + Real.sin φ ^ 2 + μh * Real.tan α * Real.sin φ ^ 2
  let c := 1 + Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2
  (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

def K_hop_minus (φ α δw : ℝ) : ℝ :=
  let μh := muHop α δw
  let a := Real.cos φ ^ 2 - μh ^ 2 * Real.sin φ ^ 2
  let b := 2 - Real.sin φ + Real.sin φ ^ 2 + μh * Real.tan α * Real.sin φ ^ 2
  let c := 1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2
  (2 * c) / (b + Real.sqrt (b ^ 2 - 4 * a * c))

def mHopPlus (φ α δw : ℝ) : ℝ := 2 * muHop α δw * K_hop_plus φ α δw / Real.tan α

def mHopMinus (φ α δw : ℝ) : ℝ := 2 * muHop α δw * K_hop_minus φ α δw / Real.tan α

def gradVec (v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  fun i j => fderiv ℝ (fun y => v y i) x (Pi.single j 1)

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

def siloDomain (D : Set Vec2) (H : ℝ) : Set Vec3 :=
  {x | horiz x ∈ D ∧ 0 < x 2 ∧ x 2 < H}

def siloTopMeasure (D : Set Vec2) : Measure Vec3 :=
  (volume.restrict D).map (fun p => mkVec3 p 0)

def siloBotMeasure (D : Set Vec2) (H : ℝ) : Measure Vec3 :=
  (volume.restrict D).map (fun p => mkVec3 p H)

def siloWallMeasure (μ_perim : Measure Vec2) (H : ℝ) : Measure Vec3 :=
  (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))).map (fun pz => mkVec3 pz.1 pz.2)

def siloBoundaryMeasure (D : Set Vec2) (μ_perim : Measure Vec2) (H : ℝ) : Measure Vec3 :=
  siloTopMeasure D + siloBotMeasure D H + siloWallMeasure μ_perim H

def bottomForce (D : Set Vec2) (H : ℝ) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, t_n (mkVec3 p H) 2

def topSurcharge (D : Set Vec2) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, -(t_n (mkVec3 p 0) 2)

def bottomMoment (D : Set Vec2) (H : ℝ) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, dotProduct p (horiz (t_n (mkVec3 p H)))

def topMoment (D : Set Vec2) (t_n : Vec3 → Vec3) : ℝ :=
  ∫ p in D, -(dotProduct p (horiz (t_n (mkVec3 p 0))))

def horizTangent (n : Vec2) : Vec2 := ![-(n 1), n 0]

def distBoundary (D : Set Vec2) (p : Vec2) : ℝ :=
  Metric.infDist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))
    ((WithLp.toLp 2 : Vec2 → EuclideanSpace ℝ (Fin 2)) '' frontier D)

def eikonalHeight (D : Set Vec2) (H φ : ℝ) (p : Vec2) : ℝ :=
  min H (distBoundary D p / Real.tan φ)

def eikonalSolid (D : Set Vec2) (H φ : ℝ) : Set Vec3 :=
  {x | horiz x ∈ D ∧ H - eikonalHeight D H φ (horiz x) < x 2 ∧ x 2 < H}

def eikonalRoofProj (D : Set Vec2) (H φ : ℝ) : Set Vec2 :=
  {p ∈ D | distBoundary D p < H * Real.tan φ}

def eikonalCapProj (D : Set Vec2) (H φ : ℝ) : Set Vec2 :=
  D \ eikonalRoofProj D H φ

def eikonalRoofNormal (φ : ℝ) (g : Vec2) : Vec3 :=
  ![-(Real.cos φ) * g 0, -(Real.cos φ) * g 1, -(Real.sin φ)]

def eikonalRoofMeasure (D : Set Vec2) (H φ : ℝ) : Measure Vec3 :=
  ((ENNReal.ofReal (1 / Real.sin φ)) • volume.restrict (eikonalRoofProj D H φ)).map
    (fun p => mkVec3 p (H - distBoundary D p / Real.tan φ))

def eikonalBoundaryMeasure (D : Set Vec2) (H φ : ℝ) : Measure Vec3 :=
  siloBotMeasure D H +
    (volume.restrict (eikonalCapProj D H φ)).map (fun p => mkVec3 p 0) +
    eikonalRoofMeasure D H φ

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

def hopperRadius (Z0 α z : ℝ) : ℝ := (Z0 - z) * Real.tan α

def disk2 (R : ℝ) : Set Vec2 := {p | vec2NormSq p < R ^ 2}

def hopperDomain (Z0 H α : ℝ) : Set Vec3 :=
  {x | 0 < x 2 ∧ x 2 < H ∧ vec2NormSq (horiz x) < (hopperRadius Z0 α (x 2)) ^ 2}

def moundDomain (B : Set Vec2) (h : Vec2 → ℝ) : Set Vec3 :=
  {x | horiz x ∈ B ∧ 0 < x 2 ∧ x 2 < h (horiz x)}

def moundBaseMeasure (B : Set Vec2) : Measure Vec3 :=
  (volume.restrict B).map (fun p => mkVec3 p 0)

def closedBall3 (x₀ : Vec3) (R : ℝ) : Set Vec3 := {x | vec3NormSq (x - x₀) ≤ R ^ 2}

def openBall3 (x₀ : Vec3) (R : ℝ) : Set Vec3 := {x | vec3NormSq (x - x₀) < R ^ 2}

end GranularArching
