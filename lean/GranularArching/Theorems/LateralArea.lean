-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SurfaceSplit

/-! # Extruding an arclength parametrization of a silo wall -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- The injective Lipschitz area formula in dimensions two and three. -/
def ParametricArea (μ : Measure Vec3) : Prop :=
  ∀ (F : Vec2 → Vec3) (S : Set Vec2), MeasurableSet S → InjOn F S →
    (∃ K, LipschitzWith K F) →
    μ.restrict (F '' S) =
      ((volume.restrict S).withDensity (fun p => ENNReal.ofReal (surfaceJacobian F p))).map F

def extrusion (γ : ℝ → Vec2) (p : Vec2) := mkVec3 (γ (p 0)) (p 1)

def parameters (E : Set ℝ) (H : ℝ) : Set Vec2 := {p | p 0 ∈ E ∧ p 1 ∈ Ioo 0 H}

variable {γ : ℝ → Vec2} {E : Set ℝ} {H : ℝ}

private lemma parameter_measurable (hE : MeasurableSet E) (H : ℝ) :
    MeasurableSet (parameters E H) :=
  (hE.preimage (measurable_pi_apply 0)).inter (measurableSet_Ioo.preimage (measurable_pi_apply 1))

private lemma extrude_injective (hi : InjOn γ E) (H : ℝ) :
    InjOn (extrusion γ) (parameters E H) := by
  intro p hp q hq he
  have hγ : γ (p 0) = γ (q 0) := by
    ext j
    fin_cases j
    · exact congrFun he 0
    · exact congrFun he 1
  ext i
  fin_cases i
  · exact hi hp.1 hq.1 hγ
  · exact congrFun he 2

private lemma extrude_lipschitz (hl : LipschitzWith 1 γ) :
    LipschitzWith 1 (extrusion γ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  simp only [NNReal.coe_one,one_mul]
  have hp := (dist_pi_le_iff (dist_nonneg (x := p) (y := q))).mp le_rfl
  have hg := hl.dist_le_mul (p 0) (q 0)
  simp only [NNReal.coe_one,one_mul] at hg
  have hf := (dist_pi_le_iff dist_nonneg).mp (hg.trans (hp 0))
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  fin_cases j
  · exact hf 0
  · exact hf 1
  · exact hp 1

/-- The tangent along an arc and the vertical tangent are orthogonal unit vectors. -/
lemma extrude_jacobian {p : Vec2} {v : Vec2}
    (hd : ∀ i, HasDerivAt (fun s => γ s i) (v i) (p 0)) (hu : vec2NormSq v = 1) :
    surfaceJacobian (extrusion γ) p = 1 := by
  let L (i : Fin 2) : Vec2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp (i : Fin 2) : HasFDerivAt (fun q : Vec2 => q i) (L i) p := hasFDerivAt_apply i p
  have hf : HasFDerivAt (extrusion γ)
      (ContinuousLinearMap.pi ![v 0 • L 0, v 1 • L 0, L 1]) p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hd 0).comp_hasFDerivAt p (hp 0)
    · exact (hd 1).comp_hasFDerivAt p (hp 0)
    · exact hp 1
  have h0 : fderiv ℝ (extrusion γ) p (Pi.single 0 1) = horizVec3 v := by
    rw [hf.fderiv]
    ext i; fin_cases i <;> simp [L,horizVec3]
  have h1 : fderiv ℝ (extrusion γ) p (Pi.single 1 1) = eZ := by
    rw [hf.fderiv]
    ext i; fin_cases i <;> simp [L,eZ]
  rw [surfaceJacobian, Matrix.det_fin_two]
  simp [h0,h1,dotProduct,vec2NormSq,Fin.sum_univ_three,Fin.sum_univ_two,horizVec3,eZ] at hu ⊢
  exact hu

private theorem param_volume (hE : MeasurableSet E) (H : ℝ) :
    MeasurePreserving (fun p : Vec2 => (p 0,p 1)) (volume.restrict (parameters E H))
      ((volume.restrict E).prod (volume.restrict (Ioo 0 H))) := by
  rw [Measure.prod_restrict]
  exact (volume_preserving_finTwoArrow ℝ).restrict_preimage (hE.prod measurableSet_Ioo)

/-- Extrusion converts arclength times depth into Euclidean area. -/
theorem extrusion_area (ha : ParametricArea euclideanArea) (hE : MeasurableSet E)
    (hi : InjOn γ E) (hl : LipschitzWith 1 γ)
    (hd : ∀ᵐ s ∂volume.restrict E, ∃ v : Vec2,
      (∀ i, HasDerivAt (fun z => γ z i) (v i) s) ∧ vec2NormSq v = 1) (H : ℝ) :
    euclideanArea.restrict (extrusion γ '' parameters E H) =
      siloWallMeasure ((volume.restrict E).map γ) H := by
  have hm := param_volume hE H
  have he : (fun p => ENNReal.ofReal (surfaceJacobian (extrusion γ) p)) =ᵐ[volume.restrict (parameters E H)] 1 := by
    filter_upwards [hm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hd)] with p hp
    obtain ⟨v,hv,hu⟩ := hp
    simp [extrude_jacobian (p := p) hv hu]
  rw [ha _ _ (parameter_measurable hE H) (extrude_injective hi H) ⟨1,extrude_lipschitz hl⟩,
    withDensity_congr_ae he,withDensity_one,siloWallMeasure]
  have hprod := Measure.map_prod_map (volume.restrict E) (volume.restrict (Ioo 0 H))
    hl.continuous.measurable (measurable_id (α := ℝ))
  rw [Measure.map_id] at hprod
  rw [hprod,← hm.map_eq,Measure.map_map (hl.continuous.measurable.prodMap measurable_id) hm.measurable,
    Measure.map_map measurable_mkVec3_prod ((hl.continuous.measurable.prodMap measurable_id).comp hm.measurable)]
  rfl


/-- A disjoint countable arclength description of a planar boundary. The sets
of parameters can be half-open, retaining corners without double counting. -/
structure PerimeterArcs (D : Set Vec2) where
  curve : ℕ → ℝ → Vec2
  part : ℕ → Set ℝ
  meas : ∀ i, MeasurableSet (part i)
  lip : ∀ i, LipschitzWith 1 (curve i)
  injective : ∀ i, InjOn (curve i) (part i)
  unit : ∀ i, ∀ᵐ s ∂volume.restrict (part i), ∃ v : Vec2,
    (∀ j, HasDerivAt (fun z => curve i z j) (v j) s) ∧ vec2NormSq v = 1
  disjoint : Pairwise (fun i j => Disjoint (curve i '' part i) (curve j '' part j))
  cover : frontier D = ⋃ i, curve i '' part i

variable {D : Set Vec2}

def PerimeterArcs.length (C : PerimeterArcs D) : Measure Vec2 :=
  Measure.sum fun i => (volume.restrict (C.part i)).map (C.curve i)

private theorem extrusion_image (γ : ℝ → Vec2) (E : Set ℝ) (H : ℝ) :
    extrusion γ '' parameters E H =
      {x | x 2 ∈ Ioo 0 H ∧ horiz x ∈ γ '' E} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨hp.2,p 0,hp.1,?_⟩
    ext i; fin_cases i <;> rfl
  · rintro ⟨hx,s,hs,he⟩
    refine ⟨![s,x 2],⟨hs,hx⟩,?_⟩
    change mkVec3 (γ s) (x 2) = x
    rw [he]
    ext i; fin_cases i <;> rfl

/-- No extra area hypothesis is needed on a vertical wall when the
injective area formula and the perimeter arcs are supplied. -/
theorem PerimeterArcs.wall (C : PerimeterArcs D) (ha : ParametricArea euclideanArea) (H : ℝ) :
    euclideanArea.restrict (siloWall D H) = siloWallMeasure C.length H := by
  let A := fun i => extrusion (C.curve i) '' parameters (C.part i) H
  have hm (i) : MeasurableSet (A i) :=
    (parameter_measurable (C.meas i) H).image_of_continuousOn_injOn
      (extrude_lipschitz (C.lip i)).continuous.continuousOn (extrude_injective (C.injective i) H)
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    rw [show A i = _ from extrusion_image (C.curve i) (C.part i) H] at hi
    rw [show A j = _ from extrusion_image (C.curve j) (C.part j) H] at hj
    exact Set.disjoint_left.mp (C.disjoint hij) hi.2 hj.2
  have he : siloWall D H = ⋃ i, A i := by
    ext x
    simp only [siloWall, C.cover, A, extrusion_image, mem_ofPred_eq, mem_iUnion]
    simp only [exists_and_left]
  rw [he,Measure.restrict_iUnion hd hm,siloWallMeasure,PerimeterArcs.length,
    Measure.prod_sum_left,Measure.map_sum measurable_mkVec3_prod.aemeasurable]
  exact Measure.sum_congr fun i => extrusion_area ha (C.meas i) (C.injective i) (C.lip i) (C.unit i) H

theorem ParametricArea.graph (ha : ParametricArea euclideanArea) :
    SatisfiesGraphAreaFormula euclideanArea := by
  intro S f hS hf
  obtain ⟨K,hK⟩ := hf
  refine ha _ _ hS (measurableEmbedding_graphParam hK.continuous.measurable).injective.injOn ?_
  refine ⟨max 1 K, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  have h1 : dist x y ≤ (↑(max 1 K) : ℝ) * dist x y :=
    le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_left (1 : NNReal) K)
  have h2 := (hK.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
    (show (K : ℝ) ≤ ↑(max 1 K) from by exact_mod_cast le_max_right (1 : NNReal) K) dist_nonneg)
  apply (dist_pi_le_iff (dist_nonneg.trans h1)).mpr
  have hc := (dist_pi_le_iff (dist_nonneg.trans h1)).mp h1
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact h2

/-- Both horizontal faces and the side follow from one general area formula. -/
theorem PerimeterArcs.boundary (C : PerimeterArcs D) (ha : ParametricArea euclideanArea)
    (hD : IsOpen D) (hfr : volume (frontier D) = 0) (hH : 0 < H) :
    boundaryArea (siloDomain D H) = siloBoundaryMeasure D C.length H :=
  boundaryArea_siloDomain ha.graph hD hfr hH (C.wall ha H)

end GranularArching
