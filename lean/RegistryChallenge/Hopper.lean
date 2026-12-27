-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def hopperRadial (x : Vec3) : Vec2 :=
  (vec2Norm (horiz x))⁻¹ • horiz x

def hopperWallNormal (α : ℝ) (x : Vec3) : Vec3 :=
  Real.cos α • horizVec3 (hopperRadial x) + Real.sin α • eZ

def hopperWallTangent (α : ℝ) (x : Vec3) : Vec3 :=
  (-Real.sin α) • horizVec3 (hopperRadial x) + Real.cos α • eZ

def hopperWallAzimuth (x : Vec3) : Vec3 :=
  horizVec3 (horizTangent (hopperRadial x))

end GranularArching
