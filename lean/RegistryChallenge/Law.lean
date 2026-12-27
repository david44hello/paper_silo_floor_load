-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def YieldField (Ω : Set Vec3) (σ : Vec3 → Mat3) (φ c : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x)) ∨
  ∃ a k : ℝ, 0 < a ∧ a < 1 / (2 * Real.sqrt 3) ∧ 0 ≤ k ∧
    φ = phiDP a ∧ c = cDP a k ∧ ∀ᵐ x ∂volume.restrict Ω, InDruckerPrager a k (σ x)

end GranularArching
