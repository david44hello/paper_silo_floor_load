-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

abbrev hopperBoundaryMeasure (Z0 H α : ℝ) (μWall : Measure Vec3) : Measure Vec3 :=
  siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
    siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall

end GranularArching
