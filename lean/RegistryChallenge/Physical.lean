-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core
public import RegistryChallenge.Test

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def euclideanArea : Measure Vec3 :=
  ENNReal.ofReal (Real.pi / 4) •
    (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 3))).map WithLp.ofLp

def boundaryArea (Ω : Set Vec3) : Measure Vec3 := euclideanArea.restrict (frontier Ω)

def RepresentsNormal (Ω : Set Vec3) (σ : Vec3 → Mat3) (b t : Vec3 → Vec3) : Prop :=
  ∀ (U : Set Vec3), IsOpen U → closure Ω ⊆ U →
    ∀ (u : Vec3 → ℝ), ContDiffOn ℝ 1 u U → ∀ i : Fin 3,
      (∫ x in Ω, u x * b x i) + (∫ x in Ω, dotProduct (levelGrad u x) (σ x i)) =
        ∫ x, u x * t x i ∂boundaryArea Ω

structure HDivTraction (Ω : Set Vec3) (σ : Vec3 → Mat3) (b t : Vec3 → Vec3) : Prop where
  openSet : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  area : IsFiniteMeasure (boundaryArea Ω)
  stress : ∀ i j, MemLp (fun x => σ x i j) 2 (volume.restrict Ω)
  force : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict Ω)
  trace : ∀ i, Integrable (fun x => t x i) (boundaryArea Ω)
  pairing : RepresentsNormal Ω σ b t

structure FluxGeometry (Ω : Set Vec3) (n : Vec3 → Vec3) : Prop where
  openSet : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  area : IsFiniteMeasure (boundaryArea Ω)
  unit : ∀ᵐ x ∂boundaryArea Ω, vec3NormSq (n x) = 1
  integrable : ∀ j, Integrable (fun x => n x j) (boundaryArea Ω)
  flux : ∀ U : Set Vec3, IsOpen U → closure Ω ⊆ U →
    ∀ v : Vec3 → Vec3, ContDiffOn ℝ 1 v U →
      (∫ x in Ω, (gradVec v x).trace) = ∫ x, dotProduct (v x) (n x) ∂boundaryArea Ω

end GranularArching
