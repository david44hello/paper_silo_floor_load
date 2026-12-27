-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def SatisfiesFreePatchEquilibrium (Ω Γ : Set Vec3) (σ : Vec3 → Mat3) : Prop :=
  ∀ v : Vec3 → Vec3, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ∩ frontier Ω ⊆ Γ →
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) Ω volume ∧
    (∫ x in Ω, frobInner (gradVec v x) (σ x)) = 0

end GranularArching
