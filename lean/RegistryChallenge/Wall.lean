-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def PlanarFlux (D : Set Vec2) (ν : Measure Vec2) (n : Vec2 → Vec2) : Prop :=
  ∀ v : Vec2 → Vec2, ContDiff ℝ 1 v →
    (∫ x in D, ∑ i : Fin 2, fderiv ℝ (fun y => v y i) x (Pi.single i 1)) =
    ∫ x, dotProduct (v x) (n x) ∂ν

abbrev wallArea (ν : Measure Vec2) (H : ℝ) :=
  ν.prod (volume.restrict (Ioo (0 : ℝ) H))

def wallPressure (n : Vec2 → Vec2) (t : Vec3 → Vec3) (pz : Vec2 × ℝ) : ℝ :=
  dotProduct (n pz.1) (horiz (t (mkVec3 pz.1 pz.2)))

def wallLateral (n : Vec2 → Vec2) (t : Vec3 → Vec3) (pz : Vec2 × ℝ) : ℝ :=
  dotProduct (horizTangent (n pz.1)) (horiz (t (mkVec3 pz.1 pz.2)))

def wallShear (n : Vec2 → Vec2) (t : Vec3 → Vec3) (pz : Vec2 × ℝ) : ℝ :=
  Real.sqrt ((t (mkVec3 pz.1 pz.2) 2) ^ 2 + wallLateral n t pz ^ 2)

end GranularArching
