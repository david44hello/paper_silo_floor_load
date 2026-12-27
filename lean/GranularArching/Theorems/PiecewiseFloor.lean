-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Adjacency
public import GranularArching.Theorems.LocalPressure

/-! # Physical floor for a finite piecewise smooth field -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Theorem 1B and the lower bound of 5A, starting from distributional
equilibrium and piecewise smooth stress, with no surface stress data.
The inner solid is partitioned into regular pieces. A local vertical
normal exists at the loaded faces, and every representative gives the
same bound. No information about friction is needed. -/
theorem piecewise_floor {r : ℕ} {P : Fin r → Set Vec3}
    {σ : Vec3 → Mat3} {A W : Set Vec3} {ρ g : ℝ}
    {n : Fin r → Vec3 → Vec3} {F : Fin r → Vec3 → Mat3} {U : Fin r → Set Vec3}
    {N : Vec3 → Vec3} {D : Set Vec2} {H φ c : ℝ}
    (hD : IsOpen D) (hne : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hfin : volume D ≠ ⊤)
    (hfaces : SharedPressureFaces A W D H φ)
    (contains : eikonalSolid D H φ ⊆ A)
    (hd : HasWeakRowDiv A σ (fun _ => (ρ*g) • eZ))
    (hy : YieldField A σ φ c)
    (hg : FluxGeometry (eikonalSolid D H φ) N)
    (hp : ∀ j, FluxGeometry (P j) (n j))
    (hsub : ∀ j, P j ⊆ eikonalSolid D H φ)
    (hv : volume.restrict (eikonalSolid D H φ) = ∑ j, volume.restrict (P j))
    (hu : ∀ j, IsOpen (U j)) (hcl : ∀ j, closure (P j) ⊆ U j)
    (hf : ∀ j i k, ContDiffOn ℝ 1 (fun x => F j x i k) (U j))
    (hs : ∀ j, F j =ᵐ[volume.restrict (P j)] σ)
    (hΩ : HalfDensityBoundary (eikonalSolid D H φ)) (hj : ∀ j, HalfDensityBoundary (P j))
    (hn : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      N x 2 < 0 ∧ ∀ v : Vec2,
        dotProduct (N x) (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0) :
    (∃ V ⊆ W, SharedPressureFaces A V D H φ ∧
      ∃ q, VerticalPatchNormal A V σ (fun _ => ρ * g) q) ∧
    ∀ (V : Set Vec3) (q : Vec3 → ℝ), SharedPressureFaces A V D H φ →
      VerticalPatchNormal A V σ (fun _ => ρ * g) q →
      (∫ p in D, q (mkVec3 p H)) ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
        (∫ p in eikonalCapProj D H φ, -q (mkVec3 p 0)) -
        (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) ∧
      (D.Nonempty → 0 < ρ * g → c = 0 →
        0 ≤ (∫ p in eikonalCapProj D H φ, -q (mkVec3 p 0)) →
        0 < ∫ p in D, q (mkVec3 p H)) := by
  have hw := hd.restrict contains
  have hmc : YieldField (eikonalSolid D H φ) σ φ c :=
    Or.inl (ae_restrict_of_ae_restrict_of_subset contains hy.mc)
  have : IsFiniteMeasure (volume.restrict (eikonalSolid D H φ)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hg.bounded.measure_lt_top
  have hb (i : Fin 3) :
      MemLp (fun _ => ((ρ * g) • eZ) i) 2 (volume.restrict (eikonalSolid D H φ)) :=
    memLp_const _
  have h := HDivTraction.of_smooth_partition hg.openSet hw hb hp hsub hv hu hcl hf hs
  have he := roof_of_regular_pieces hD hne hfr hH hφ ha hw hb hmc hg hp hsub hv hu hcl hf hs hΩ hj hn
  obtain ⟨V,hV,hpr,hq⟩ := eikonal_vertical_trace hD hne hH hφ hfaces h
  refine ⟨⟨V,hV,hpr,_,by simpa [eZ] using hq⟩,?_⟩
  intro S q hS hq'
  have har := (ha.eikonal hD hne hfr hH hφ).eq_eikonalBoundaryMeasure hD hne hφ
  obtain ⟨hf',hc⟩ := eikonal_pressure_agrees (q := q) hD hne hH hφ har hS
    (by simpa [eZ] using hq') h
  have ht := (h.body har).tests (fun _ => eZ) contDiff_const
  have hl := theorem_1B_eikonal_floor hH.le hφ hD.measurableSet hfin he ht.1 ht.2.2
  unfold bottomForce at hl
  rw [integral_congr_ae hf', integral_congr_ae (hc.mono fun _ hx => congrArg Neg.neg hx)] at hl
  refine ⟨hl,?_⟩
  intro hDne hρ hc0 hq0
  rw [hc0, zero_div, zero_mul, sub_zero] at hl
  exact (add_pos_of_pos_of_nonneg (mul_pos hρ
    (eikonal_height_positive hD hne hDne hfin hH hφ)) hq0).trans_le hl

end GranularArching
