-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def horizontalGradient (f : Vec2 → ℝ) (p : Vec2) : Vec2 :=
  fun i => fderiv ℝ f p (Pi.single i 1)

def graphParam (f : Vec2 → ℝ) (p : Vec2) : Vec3 := mkVec3 p (f p)

def surfaceJacobian (F : Vec2 → Vec3) (p : Vec2) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 =>
    dotProduct (fderiv ℝ F p (Pi.single i 1)) (fderiv ℝ F p (Pi.single j 1))))

def graphJacobian (f : Vec2 → ℝ) (p : Vec2) : ℝ :=
  Real.sqrt (1 + vec2NormSq (horizontalGradient f p))

def graphNormal (f : Vec2 → ℝ) (p : Vec2) : Vec3 :=
  (graphJacobian f p)⁻¹ • mkVec3 (horizontalGradient f p) (-1)

def eikonalElevation (D : Set Vec2) (H φ : ℝ) (p : Vec2) : ℝ :=
  H - eikonalHeight D H φ p

def graphAreaMeasure (S : Set Vec2) (f : Vec2 → ℝ) : Measure Vec3 :=
  ((volume.restrict S).withDensity
    (fun p => ENNReal.ofReal (surfaceJacobian (graphParam f) p))).map (graphParam f)

def SatisfiesGraphAreaFormula (ν : Measure Vec3) : Prop :=
  ∀ (S : Set Vec2) (f : Vec2 → ℝ), MeasurableSet S → (∃ K, LipschitzWith K f) →
    ν.restrict (graphParam f '' S) = graphAreaMeasure S f

def HasGraphShearTrace (f : Vec2 → ℝ) (H φ c : ℝ) (μ : Measure Vec3)
    (t_n : Vec3 → Vec3) : Prop :=
  ∀ᵐ x ∂μ, x 2 ∈ Ioo 0 H →
    let n := graphNormal f (horiz x)
    vec3Norm (t_n x - dotProduct n (t_n x) • n) ≤ dotProduct n (t_n x) * Real.tan φ + c

end GranularArching
