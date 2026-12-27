-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def levelGrad (s : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun j => fderiv ℝ s x (Pi.single j 1)

end GranularArching
