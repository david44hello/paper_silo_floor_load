-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SharedFace

/-! # Vertical traction on the floor and the strict cap

The outward vertical traction is the floor pressure at depth `H` and the
negative of the surcharge at depth zero. Only an integrable representative
of its scalar weak pairing is needed on the ambient body. On a common open
patch the inner solid supplies both such a representative and the finite
area used for uniqueness.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {A B U V : Set Vec3} {σ : Vec3 → Mat3} {b t : Vec3 → Vec3} {f q : Vec3 → ℝ}

/-- Scalar weak normal for row 2 of the stress, with vertical divergence `f`.
The trace `q` is signed with respect to the outward normal. -/
structure VerticalPatchNormal (A U : Set Vec3) (σ : Vec3 → Mat3) (f q : Vec3 → ℝ) : Prop where
  trace : IntegrableOn q U (boundaryArea A)
  pairing : ∀ u : Vec3 → ℝ, ContDiff ℝ 1 u → (∀ x ∉ U, u x = 0) →
    (∀ x ∉ U, levelGrad u x = 0) →
    (∫ x in A, u x * f x) + (∫ x in A, dotProduct (levelGrad u x) (σ x 2)) =
      ∫ x, u x * q x ∂boundaryArea A

theorem PatchNormal.vertical (h : PatchNormal A U σ b t) :
    VerticalPatchNormal A U σ (fun x => b x 2) (fun x => t x 2) :=
  ⟨h.trace 2, fun u hu h0 hd => h.pairing u hu h0 hd 2⟩

private lemma common_boundary_area (hv : IsOpen V) (he : V ∩ A = V ∩ B) :
    (boundaryArea A).restrict V = (boundaryArea B).restrict V := by
  have hcl {S T : Set Vec3} (h : V ∩ S = V ∩ T) {x : Vec3} (hx : x ∈ V)
      (hs : x ∈ closure S) : x ∈ closure T := by
    have hm : x ∈ closure (V ∩ S) := hv.inter_closure ⟨hx, hs⟩
    rw [h] at hm
    exact closure_mono inter_subset_right hm
  have hc : V ∩ Aᶜ = V ∩ Bᶜ := by
    ext x
    have hx := Set.ext_iff.mp he x
    simp only [mem_inter_iff, mem_compl_iff] at hx ⊢
    tauto
  unfold boundaryArea
  rw [Measure.restrict_restrict hv.measurableSet, Measure.restrict_restrict hv.measurableSet,
    frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure]
  congr 1
  ext x
  exact ⟨fun ⟨hx, ha, hc'⟩ => ⟨hx, hcl he hx ha, hcl hc hx hc'⟩,
    fun ⟨hx, hb, hc'⟩ => ⟨hx, hcl he.symm hx hb, hcl hc.symm hx hc'⟩⟩

/-- Transfer the scalar functional across a shared open patch. No geometry
or trace away from the patch on the receiving body is needed. -/
theorem VerticalPatchNormal.transfer (h : VerticalPatchNormal A U σ f q)
    (hv : IsOpen V) (hsub : V ⊆ U) (he : V ∩ A = V ∩ B) :
    VerticalPatchNormal B V σ f q := by
  have hm := common_boundary_area hv he
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn
    rw [← hm]
    exact h.trace.mono_set hsub
  intro u hu h0 hd
  have hi (g : Vec3 → ℝ) (hg : ∀ x ∉ V, g x = 0) : ∫ x in B, g x = ∫ x in A, g x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict B) hg,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict A) hg,
      Measure.restrict_restrict hv.measurableSet, Measure.restrict_restrict hv.measurableSet, he]
  have hz (g : Vec3 → ℝ) (x : Vec3) (hx : x ∉ V) : u x * g x = 0 := by rw [h0 x hx, zero_mul]
  rw [hi _ (hz f), hi _ (fun x hx => by simp [hd x hx]),
    h.pairing u hu (fun x hx => h0 x (mt (@hsub x) hx)) (fun x hx => hd x (mt (@hsub x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := boundaryArea A) (hz q),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := boundaryArea B) (hz q), hm]

/-- Zero the two unused rows to apply vector trace uniqueness. -/
private theorem VerticalPatchNormal.project (h : VerticalPatchNormal A V σ f q)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (ha : IsFiniteMeasure ((boundaryArea A).restrict V)) :
    PatchNormal A V (fun x => Matrix.of ![0, 0, σ x 2])
      (fun x => ![0, 0, f x]) (fun x => ![0, 0, q x]) := by
  refine ⟨ho, hb, ha, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact integrableOn_zero
    · exact integrableOn_zero
    · exact h.trace
  intro u hu h0 hd i
  fin_cases i
  · simp [dotProduct, Matrix.of_apply]
  · simp [dotProduct, Matrix.of_apply]
  · exact h.pairing u hu h0 hd

/-- A scalar ambient trace agrees with the vertical component of the inner
trace wherever the bodies coincide locally. Compare on the inner body so
that boundedness and a finite boundary measure are only needed there. -/
theorem PatchNormal.vertical_locality (h : PatchNormal B V σ b t)
    (hA : VerticalPatchNormal A U σ (fun x => b x 2) q)
    (hv : IsOpen V) (hsub : V ⊆ U) (he : V ∩ B = V ∩ A) :
    ∀ᵐ x ∂boundaryArea B, x ∈ V → t x 2 = q x := by
  have hi := h.vertical.project h.openSet h.bounded h.area
  have ho := (hA.transfer hv hsub he.symm).project h.openSet h.bounded h.area
  filter_upwards [hi.locality ho hv rfl] with x hx
  exact fun hxv => congrFun (hx hxv) 2

variable {D : Set Vec2} {H φ : ℝ}

/-- A neighborhood of the whole floor and just the strict part of the cap.
The ambient body agrees with the prism over `D` locally in `U`. -/
structure SharedPressureFaces (A U : Set Vec3) (D : Set Vec2) (H φ : ℝ) : Prop where
  openSet : IsOpen U
  floor : ∀ p ∈ D, mkVec3 p H ∈ U
  cap : ∀ p ∈ D, H * Real.tan φ < distBoundary D p → mkVec3 p 0 ∈ U
  slab : ∀ x ∈ U, horiz x ∈ D → (x ∈ A ↔ 0 < x 2 ∧ x 2 < H)

theorem SharedPrismFaces.pressure (h : SharedPrismFaces A U D H) (φ : ℝ) :
    SharedPressureFaces A U D H φ :=
  ⟨h.1, fun p hp => (h.2.1 p hp).2, fun p hp _ => (h.2.1 p hp).1, h.2.2⟩

private lemma horizontal_projection (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

/-- Below the sloping roof and over the strict cap, the eikonal solid
and the ambient body coincide. This open set still covers the required faces. -/
theorem SharedPressureFaces.localize (hpr : SharedPressureFaces A U D H φ)
    (hD : IsOpen D) (hp : D ≠ univ) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    ∃ V ⊆ U, SharedPressureFaces A V D H φ ∧ V ∩ eikonalSolid D H φ = V ∩ A := by
  let V := {x : Vec3 | x ∈ U ∧ horiz x ∈ D ∧
    (eikonalElevation D H φ (horiz x) < x 2 ∨ H * Real.tan φ < distBoundary D (horiz x))}
  have hc : Continuous horiz := by unfold horiz; fun_prop
  have ho : IsOpen V := hpr.openSet.inter ((hD.preimage hc).inter
    ((isOpen_lt ((lipschitz_eikonalElevation D H φ).choose_spec.continuous.comp hc)
      (continuous_apply 2)).union (isOpen_lt continuous_const ((continuous_distBoundary D).comp hc))))
  refine ⟨V, fun _ hx => hx.1, ⟨ho, ?_, ?_, fun x hx => hpr.slab x hx.1⟩, ?_⟩
  · intro p hd
    simp only [V, mem_ofPred_eq, horizontal_projection]
    exact ⟨hpr.floor p hd, hd, Or.inl (eikonalElevation_lt_height hD hp hH hφ hd)⟩
  · intro p hd hs
    simp only [V, mem_ofPred_eq, horizontal_projection]
    exact ⟨hpr.cap p hd hs, hd, Or.inr hs⟩
  ext x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, (hpr.slab x hx.1 hx.2.1).mpr (eikonalSolid_subset_siloDomain D H φ he).2⟩
  · rintro ⟨hx, ha⟩
    obtain ⟨hz, hu⟩ := (hpr.slab x hx.1 hx.2.1).mp ha
    refine ⟨hx, hx.2.1, ?_, hu⟩
    change eikonalElevation D H φ (horiz x) < x 2
    rcases hx.2.2 with hl | hs
    · exact hl
    · rw [(eikonalElevation_on_cap hφ ⟨hx.2.1, fun hh => (not_lt_of_ge hs.le) hh.2⟩).1]
      exact hz

/-- Existence of an ambient scalar weak trace on a neighborhood of the
loaded faces follows from the inner trace alone. -/
theorem eikonal_vertical_trace (hD : IsOpen D) (hp : D ≠ univ)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hpr : SharedPressureFaces A U D H φ)
    (h : HDivTraction (eikonalSolid D H φ) σ b t) :
    ∃ V ⊆ U, SharedPressureFaces A V D H φ ∧
      VerticalPatchNormal A V σ (fun x => b x 2) (fun x => t x 2) := by
  obtain ⟨V, hsub, hv, he⟩ := hpr.localize hD hp hH hφ
  exact ⟨V, hsub, hv, (h.patch V).vertical.transfer hv.openSet Subset.rfl he⟩

/-- Almost-everywhere equality of the vertical densities on the floor and
on the cap, including the case of a cap consisting only of threshold points. -/
theorem eikonal_pressure_agrees (hD : IsOpen D) (hp : D ≠ univ)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (harea : boundaryArea (eikonalSolid D H φ) = eikonalBoundaryMeasure D H φ)
    (hpr : SharedPressureFaces A U D H φ)
    (hA : VerticalPatchNormal A U σ (fun x => b x 2) q)
    (h : HDivTraction (eikonalSolid D H φ) σ b t) :
    (∀ᵐ p ∂volume.restrict D, t (mkVec3 p H) 2 = q (mkVec3 p H)) ∧
    (∀ᵐ p ∂volume.restrict (eikonalCapProj D H φ), t (mkVec3 p 0) 2 = q (mkVec3 p 0)) := by
  obtain ⟨V, hsub, hv, he⟩ := hpr.localize hD hp hH hφ
  have hl := (h.patch V).vertical_locality hA hv.openSet hsub he
  rw [harea, eikonalBoundaryMeasure, ae_add_measure_iff, ae_add_measure_iff] at hl
  constructor
  · have hm := ae_of_ae_map (μ := volume.restrict D) (measurable_mkVec3_const H).aemeasurable hl.1.1
    filter_upwards [hm, ae_restrict_mem hD.measurableSet] with p hx hd using hx (hv.floor p hd)
  · have hm := ae_of_ae_map (measurable_mkVec3_const 0).aemeasurable hl.1.2
    have hc : MeasurableSet (eikonalCapProj D H φ) :=
      hD.measurableSet.diff (measurableSet_eikonalRoofProj hD H φ)
    filter_upwards [hm, ae_restrict_mem hc, cap_strict_ae hD hp hH hφ] with p hx hd hs
    exact hx (hv.cap p hd.1 hs)

/-- Both physical loads integrate L¹ planar densities, even though the
ambient trace need not be prescribed at threshold points. -/
theorem eikonal_pressure_integrable (hD : IsOpen D) (hp : D ≠ univ)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (harea : boundaryArea (eikonalSolid D H φ) = eikonalBoundaryMeasure D H φ)
    (hpr : SharedPressureFaces A U D H φ)
    (hA : VerticalPatchNormal A U σ (fun x => b x 2) q)
    (h : HDivTraction (eikonalSolid D H φ) σ b t) :
    IntegrableOn (fun p => q (mkVec3 p H)) D volume ∧
    IntegrableOn (fun p => -q (mkVec3 p 0)) (eikonalCapProj D H φ) volume := by
  obtain ⟨hf, hc⟩ := eikonal_pressure_agrees hD hp hH hφ harea hpr hA h
  have ht := h.trace 2
  rw [harea, eikonalBoundaryMeasure, integrable_add_measure, integrable_add_measure,
    siloBotMeasure] at ht
  exact ⟨(ht.1.1.comp_measurable (measurable_mkVec3_const H)).congr hf,
    ((ht.1.2.comp_measurable (measurable_mkVec3_const 0)).congr hc).neg⟩

variable {ρ g c : ℝ}

/-- The physical force bound and strict positivity with only an ambient
scalar vertical trace. The integrals use the outward sign on each face. -/
theorem local_floor_pressure
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : SharedPressureFaces A U D H φ)
    (hA : VerticalPatchNormal A U σ (fun _ => ρ * g) q)
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    (∫ p in D, q (mkVec3 p H)) ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      (∫ p in eikonalCapProj D H φ, -q (mkVec3 p 0)) -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) ∧
    (D.Nonempty → 0 < ρ * g → c = 0 → 0 ≤ (∫ p in eikonalCapProj D H φ, -q (mkVec3 p 0)) →
      0 < ∫ p in D, q (mkVec3 p H)) := by
  have harea := (ha.eikonal hD hp hfr hH hφ).eq_eikonalBoundaryMeasure hD hp hφ
  obtain ⟨hf, hc⟩ := eikonal_pressure_agrees (q := q) hD hp hH hφ harea hpr
    (by simpa [eZ] using hA) h
  have hfloor : bottomForce D H t = ∫ p in D, q (mkVec3 p H) := integral_congr_ae hf
  have hcap : topSurcharge (eikonalCapProj D H φ) t =
      ∫ p in eikonalCapProj D H φ, -q (mkVec3 p 0) :=
    integral_congr_ae (hc.mono fun _ hx => congrArg Neg.neg hx)
  have hresult := continuum_eikonal hD hp hfr hfin hH hφ ha h hy hl
  rw [hfloor, hcap] at hresult
  refine ⟨hresult, ?_⟩
  intro hne hρ hc0 hq
  rw [hc0, zero_div, zero_mul, sub_zero] at hresult
  exact (add_pos_of_pos_of_nonneg (mul_pos hρ
    (eikonal_height_positive hD hp hne hfin hH hφ)) hq).trans_le hresult

/-- The conclusion of `local_floor` for any extension of the measured
vertical traction to a vector. The two horizontal components are arbitrary. -/
theorem local_floor_vertical {t' : Vec3 → Vec3}
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : SharedPressureFaces A U D H φ)
    (hA : VerticalPatchNormal A U σ (fun _ => ρ * g) (fun x => t' x 2))
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    bottomForce D H t' ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      topSurcharge (eikonalCapProj D H φ) t' -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) ∧
    (D.Nonempty → 0 < ρ * g → c = 0 → 0 ≤ topSurcharge (eikonalCapProj D H φ) t' →
      0 < bottomForce D H t') :=
  local_floor_pressure hD hp hfr hfin hH hφ ha hpr hA h hy hl

/-- At or beyond the critical depth the threshold is null. The neighborhood
need only cover the floor, and positivity needs no sign condition at the top. -/
theorem local_floor_pressure_deep
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hdeep : ∀ p ∈ D, distBoundary D p ≤ H * Real.tan φ)
    (hu : IsOpen U) (hf : ∀ p ∈ D, mkVec3 p H ∈ U)
    (hs : ∀ x ∈ U, horiz x ∈ D → (x ∈ A ↔ 0 < x 2 ∧ x 2 < H))
    (hA : VerticalPatchNormal A U σ (fun _ => ρ * g) q)
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    (∫ p in D, q (mkVec3 p H)) ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) -
      (c / Real.tan φ) * volume.real D ∧
    (D.Nonempty → 0 < ρ * g → c = 0 → 0 < ∫ p in D, q (mkVec3 p H)) := by
  have hpr : SharedPressureFaces A U D H φ :=
    ⟨hu, hf, fun p hd ht => (not_lt_of_ge (hdeep p hd) ht).elim, hs⟩
  have hn : volume (eikonalCapProj D H φ) = 0 := by
    apply measure_mono_null _ (cap_level_null hD hp hH hφ)
    rintro p ⟨hd, hr⟩
    exact ⟨hd, le_antisymm (hdeep p hd) (le_of_not_gt fun hlt => hr ⟨hd, hlt⟩)⟩
  have hr : eikonalRoofProj D H φ =ᵐ[volume] D := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with p hx
    exact ⟨fun hy => hy.1, fun hd => by_contra fun hy => hx ⟨hd, hy⟩⟩
  have hresult := local_floor_pressure hD hp hfr hfin hH hφ ha hpr hA h hy hl
  rw [Measure.restrict_eq_zero.mpr hn, integral_zero_measure, add_zero,
    Measure.real, measure_congr hr] at hresult
  exact ⟨hresult.1, fun hne hρ hc => hresult.2 hne hρ hc le_rfl⟩

end GranularArching
