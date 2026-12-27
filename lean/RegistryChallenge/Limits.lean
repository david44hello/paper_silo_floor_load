-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def OneSidedFlux (Ω : Set Vec3) (σ : Vec3 → Mat3) (x n t : Vec3) : Prop :=
  ∃ S : Set Vec3, IsOpen S ∧ S ⊆ Ω ∧ x ∈ closure S ∧
    Tendsto (fun y => (σ y).mulVec n) (𝓝 x ⊓ ae (volume.restrict S)) (𝓝 t)

end GranularArching
