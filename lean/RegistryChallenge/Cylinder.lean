-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def circlePerimeterMeasure (R : ℝ) : Measure Vec2 :=
  (volume.restrict (Ioo 0 (2 * Real.pi * R))).map
    (fun s => ![R * Real.cos (s / R), R * Real.sin (s / R)])

def CircularWallCoulomb (R H μw cw : ℝ) (t_n : Vec3 → Vec3) : Prop :=
  ∀ᵐ pz ∂((circlePerimeterMeasure R).prod (volume.restrict (Ioo 0 H))),
    let n := R⁻¹ • pz.1
    let tr := t_n (mkVec3 pz.1 pz.2)
    let σnn := dotProduct n (horiz tr)
    let σnt := dotProduct (horizTangent n) (horiz tr)
    0 ≤ σnn ∧ Real.sqrt (tr 2 ^ 2 + σnt ^ 2) ≤ μw * σnn + cw

end GranularArching
