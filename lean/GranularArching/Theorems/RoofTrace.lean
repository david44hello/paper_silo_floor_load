-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Transfer

/-! # Boundary shear from an interior limit of normal fluxes -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {Ω S U : Set Vec3} {σ : Vec3 → Mat3} {t n b : Vec3 → Vec3} {φ c H ρ g : ℝ}
    {D : Set Vec2}

/-- A one-sided flux limit. The open piece can depend on the boundary point,
and values on exceptional sets of volume zero do not matter. -/
def OneSidedFlux (Ω : Set Vec3) (σ : Vec3 → Mat3) (x n t : Vec3) : Prop :=
  ∃ S : Set Vec3, IsOpen S ∧ S ⊆ Ω ∧ x ∈ closure S ∧
    Tendsto (fun y => (σ y).mulVec n) (𝓝 x ⊓ ae (volume.restrict S)) (𝓝 t)

private theorem interior_filter {x : Vec3} (hs : IsOpen S) (hx : x ∈ closure S) :
    (𝓝 x ⊓ ae (volume.restrict S)).NeBot := by
  rw [inf_neBot_iff]
  intro A hA B hB
  obtain ⟨V,hVA,hV,hxV⟩ := mem_nhds_iff.mp hA
  have hp := (hV.inter hs).measure_pos volume (mem_closure_iff.mp hx V hV hxV)
  by_contra hn
  have hsub : V ∩ S ⊆ Bᶜ ∩ S :=
    fun y hy => ⟨fun hb => hn ⟨y,hVA hy.1,hb⟩,hy.2⟩
  have hzero : volume.restrict S Bᶜ = 0 := hB
  rw [Measure.restrict_apply' hs.measurableSet] at hzero
  exact hp.ne' (measure_mono_null hsub hzero)

/-- A one-sided normal flux inherits the effective shear law, even when
the stress representative need not have a matrix value on the roof. -/
theorem OneSidedFlux.shear {x N T : Vec3} (h : OneSidedFlux Ω σ x N T)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hn : vec3NormSq N = 1)
    (hMC : ∀ᵐ y ∂volume.restrict Ω, InMohrCoulomb φ c (σ y)) :
    vec3Norm (T - dotProduct N T • N) ≤ dotProduct N T * Real.tan φ + c := by
  obtain ⟨P,hP,hs,hx,hlim⟩ := h
  let _ := interior_filter hP hx
  have hc : IsClosed {v : Vec3 | vec3Norm (v - dotProduct N v • N) ≤
      dotProduct N v * Real.tan φ + c} := by
    simp only [vec3Norm, vec3NormSq, dotProduct, Fin.sum_univ_three]
    apply isClosed_le <;> fun_prop
  apply hc.mem_of_tendsto hlim
  filter_upwards [(ae_restrict_of_ae_restrict_of_subset hs hMC).filter_mono
    (inf_le_right (a := 𝓝 x))] with y hy
  have hherm : (σ y).IsHermitian := by
    have hh := isHermitian_add_smul_one hy.1 (-(c / Real.tan φ))
    simpa [add_assoc, ← add_smul] using hh
  exact ((lemma_1_mc_equiv hφ hherm).mp hy N hn).2

/-- Continuous stress and the classical normal supply the one-sided limit. -/
theorem FluxGeometry.oneSided (hg : FluxGeometry Ω n) (hu : IsOpen U) (hΩ : closure Ω ⊆ U)
    (hσ : ∀ i j, ContDiffOn ℝ 1 (fun x => σ x i j) U)
    (h : HDivTraction Ω σ (rowDiv σ) t) :
    ∀ᵐ x ∂boundaryArea Ω, OneSidedFlux Ω σ x (n x) (t x) := by
  filter_upwards [h.eq_mulVec hg hu hΩ hσ, boundaryArea_supported Ω] with x he hx
  rw [he]
  refine ⟨Ω,h.openSet,Subset.rfl,hx.1,?_⟩
  have hc : ContinuousAt (fun y => (σ y).mulVec (n x)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply ContinuousOn.continuousAt _ (hu.mem_nhds (hΩ hx.1))
    change ContinuousOn (fun y => ∑ j : Fin 3, σ y i j * n x j) U
    exact continuousOn_finsetSum Finset.univ (f := fun j y => σ y i j * n x j)
      fun j _ => (hσ i j).continuousOn.mul continuousOn_const
  exact hc.tendsto.mono_left inf_le_left

/-- A global Gauss–Green balance on the eikonal solid, the standard graph
area formula and one-sided flux limits suffice for the full representation. -/
theorem roof_representation_of_limits
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (h : HDivTraction (eikonalSolid D H φ) σ b t)
    (hMC : ∀ᵐ y ∂volume.restrict (eikonalSolid D H φ), InMohrCoulomb φ c (σ y))
    (hl : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      OneSidedFlux (eikonalSolid D H φ) σ x
        (graphNormal (eikonalElevation D H φ) (horiz x)) (t x)) :
    HasEikonalRoofRepresentation D H φ c σ b t := by
  have har : HasEikonalGraphArea D H φ (boundaryArea (eikonalSolid D H φ)) :=
    ha.eikonal hD hp hfr hH hφ
  apply hasEikonalRoofRepresentation_of_graph hD hp hφ har h.gaussGreen
  filter_upwards [hl, har.ae_normal_iff hD hp hφ] with x hx hn
  intro hz
  exact (hx hz).shear hφ (((hn hz _).mp rfl).1) hMC


/-- Smooth roof data. The only facts about the normal used here are its orientation
and orthogonality to the tangent plane, in addition to the classical flux formula. -/
theorem roof_representation_of_smooth
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hg : FluxGeometry (eikonalSolid D H φ) n)
    (hu : IsOpen U) (hΩ : closure (eikonalSolid D H φ) ⊆ U)
    (hσ : ∀ i j, ContDiffOn ℝ 1 (fun x => σ x i j) U)
    (hMC : ∀ᵐ y ∂volume.restrict (eikonalSolid D H φ), InMohrCoulomb φ c (σ y))
    (hn : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      n x 2 < 0 ∧ ∀ v : Vec2,
        dotProduct (n x) (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0) :
    HasEikonalRoofRepresentation D H φ c σ (rowDiv σ) (fun x => (σ x).mulVec (n x)) := by
  have ht := hg.smooth hu hΩ hσ
  have har : HasEikonalGraphArea D H φ (boundaryArea (eikonalSolid D H φ)) :=
    ha.eikonal hD hp hfr hH hφ
  apply roof_representation_of_limits hD hp hfr hH hφ ha ht hMC
  filter_upwards [har.ae_normal_iff hD hp hφ,hn,hg.unit,hg.oneSided hu hΩ hσ ht]
    with x he hx hunit hlim
  intro hz
  rw [← (he hz (n x)).mpr ⟨hunit,hx hz⟩]
  exact hlim

/-- Theorem 5C(i) for a one-sided flux trace. Bound the pressure shift
in the volume first and then take the flux limit. No pointwise value
of any material parameter on the sloping roof enters this proof. -/
theorem variable_eikonal_floor_of_limits
    {θ k r : Vec3 → ℝ} {rmin rmax θmin kmax : ℝ}
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hsub : eikonalSolid D H φ ⊆ Ω)
    (hmin : 0 ≤ rmin) (hg : 0 ≤ g)
    (hrm : AEStronglyMeasurable r (volume.restrict Ω))
    (hr : ∀ᵐ x ∂volume.restrict Ω, rmin ≤ r x ∧ r x ≤ rmax)
    (hθ : 0 < θmin)
    (hb : ∀ᵐ x ∂volume.restrict Ω, θmin ≤ θ x ∧ θ x ≤ φ ∧ 0 ≤ k x ∧ k x ≤ kmax)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb (θ x) (k x) (σ x))
    (h : HDivTraction (eikonalSolid D H φ) σ (fun x => (r x * g) • eZ) t)
    (hl : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      OneSidedFlux (eikonalSolid D H φ) σ x
        (graphNormal (eikonalElevation D H φ) (horiz x)) (t x)) :
    VariableEikonalFloorBounds D H φ (eikonalEffectiveCohesion Ω θ k φ) rmin g r t := by
  have hc := theorem_5C_heterogeneous_cone_inclusion_ae (σ := σ) hφ
    (eikonal_shift_bounded_of_bounds hθ hφ.2 hb) (by
      filter_upwards [hb,hMC] with x hx ht using ⟨hθ.trans_le hx.1,hx.2.1,ht⟩)
  have he := roof_representation_of_limits hD hp hfr hH hφ ha h
    (ae_restrict_of_ae_restrict_of_subset hsub hc) hl
  have har : HasEikonalGraphArea D H φ (boundaryArea (eikonalSolid D H φ)) :=
    ha.eikonal hD hp hfr hH hφ
  obtain ⟨hw,hle⟩ := eikonal_weight_lower_bound hH.le hφ hD.measurableSet hfin hsub hrm hr hmin hg
  have hres := eikonal_floor_of_variable_density hφ hfin he hw
    ((h.body (har.eq_eikonalBoundaryMeasure hD hp hφ)).traction 2)
  exact ⟨hle, hres, (sub_le_sub (add_le_add hle le_rfl) le_rfl).trans hres⟩

end GranularArching
