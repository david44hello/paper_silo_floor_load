-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core
public import RegistryChallenge.Test
public import RegistryChallenge.Graph

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def levelNormal (s : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  (vec3Norm (levelGrad s x))⁻¹ • levelGrad s x

section
variable {α : Type*} [MeasurableSpace α]
def LocalDefiningFunctions (Ω : Set Vec3) (μ : Measure Vec3)
    (ν : Measure α) (X N : α → Vec3) : Prop :=
  ∀ᵐ a ∂ν, ∃ U ∈ 𝓝 (X a), ∃ s : Vec3 → ℝ,
    ContDiffAt ℝ 2 s (X a) ∧ levelGrad s (X a) ≠ 0 ∧
    (∀ᵐ y ∂volume.restrict Ω, y ∈ U → s y < 0) ∧
    (∀ᵐ y ∂μ, y ∈ U → s y ≤ 0) ∧
    ∀ᵐ b ∂ν, X b ∈ U → s (X b) = 0 ∧ levelNormal s (X b) = N b
end

def planarLevelNormal (f : Vec2 → ℝ) (p : Vec2) : Vec2 :=
  (vec2Norm (horizontalGradient f p))⁻¹ • horizontalGradient f p

def PlanarDefiningFunctions (D : Set Vec2) (ν : Measure Vec2) (m : Vec2 → Vec2) : Prop :=
  ∀ᵐ p ∂ν, ∃ U ∈ 𝓝 p, ∃ f : Vec2 → ℝ,
    ContDiffAt ℝ 2 f p ∧ horizontalGradient f p ≠ 0 ∧
    (∀ q ∈ D, q ∈ U → f q < 0) ∧
    ∀ᵐ q ∂ν, q ∈ U → f q = 0 ∧ planarLevelNormal f q = m q

end GranularArching
