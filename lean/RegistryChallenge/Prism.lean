-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Physical

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

structure PatchNormal (A V : Set Vec3) (σ : Vec3 → Mat3) (b t : Vec3 → Vec3) : Prop where
  openSet : IsOpen A
  bounded : Bornology.IsBounded A
  area : IsFiniteMeasure ((boundaryArea A).restrict V)
  trace : ∀ i, IntegrableOn (fun x => t x i) V (boundaryArea A)
  pairing : ∀ u : Vec3 → ℝ, ContDiff ℝ 1 u → (∀ x ∉ V, u x = 0) →
    (∀ x ∉ V, levelGrad u x = 0) → ∀ i : Fin 3,
    (∫ x in A, u x * b x i) + (∫ x in A, dotProduct (levelGrad u x) (σ x i)) =
      ∫ x, u x * t x i ∂boundaryArea A

def ContainsPrism (A : Set Vec3) (D : Set Vec2) (H : ℝ) : Prop :=
  siloDomain D H ⊆ A ∧ ∀ x ∈ A, horiz x ∈ D → 0 < x 2 ∧ x 2 < H

def SharedPrismFaces (A U : Set Vec3) (D : Set Vec2) (H : ℝ) : Prop :=
  IsOpen U ∧ (∀ p ∈ D, mkVec3 p 0 ∈ U ∧ mkVec3 p H ∈ U) ∧
    ∀ x ∈ U, horiz x ∈ D → (x ∈ A ↔ 0 < x 2 ∧ x 2 < H)

end GranularArching
