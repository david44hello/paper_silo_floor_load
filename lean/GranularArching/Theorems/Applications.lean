-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.ContinuumLaws
public import GranularArching.Theorems.SurfaceSplit
public import GranularArching.Theorems.VariableFrame
public import GranularArching.Theorems.Pieces

/-! # Physical applications on specific domains -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {R H φ ρ g c : ℝ} {Ω : Set Vec3} {σ : Vec3 → Mat3} {t tR : Vec3 → Vec3}

/-- The disk in Theorems 1B, 3(3), and 5A. Both comparisons in Corollary 1.1
apply to the true ambient floor load. The deep cap has measure zero. -/
theorem physical_disk (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H) (hρ : 0 < ρ * g)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : ContainsPrism Ω (disk2 R) H)
    (hA : HDivTraction Ω σ (fun _ => (ρ * g) • eZ) t)
    (h : HDivTraction (eikonalSolid (disk2 R) H φ) σ (fun _ => (ρ * g) • eZ) tR)
    (hy : YieldField Ω σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation (disk2 R) H φ) H φ c
        (boundaryArea (eikonalSolid (disk2 R) H φ)) tR ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid (disk2 R) H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid (disk2 R) H φ) σ x
          (graphNormal (eikonalElevation (disk2 R) H φ) (horiz x)) (tR x))) :
    bottomForce (disk2 R) H t ≥
      Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - c) ∧
    (bottomForce (disk2 R) H t = 0 → R ≤ 3 * c / (ρ * g)) ∧
    (c = 0 → ∀ μw : ℝ, muCrit φ < μw →
      ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) <
        (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ ∧
      ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) < bottomForce (disk2 R) H t) := by
  have hH := (div_pos hR (tan_pos_of_mem_Ioo hφ)).trans_le hdeep
  have hfin : volume (disk2 R) ≠ ⊤ := by rw [volume_disk2 hR.le]; exact ENNReal.ofReal_ne_top
  have bound := (physical_floor (disk_open R) (disk_ne_univ hR) (disk_frontier_null hR)
    hfin hH hφ ha hpr hA h hy hl).1
  rw [integral_eikonalHeight_disk2 hR hφ hdeep, volume_real_eikonalRoofProj_disk2 hR hφ hdeep,
    topSurcharge, Measure.restrict_eq_zero.mpr (volume_eikonalCapProj_disk2 hR hφ hdeep),
    integral_zero_measure, add_zero] at bound
  have hf : bottomForce (disk2 R) H t ≥
      Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - c) := by
    convert bound using 1
    ring
  refine ⟨hf,?_,?_⟩
  · intro he
    rw [he] at hf
    have hpos : 0 < Real.pi * R ^ 2 / Real.tan φ :=
      div_pos (by positivity) (tan_pos_of_mem_Ioo hφ)
    rw [le_div_iff₀ hρ]
    have hl' := nonpos_of_mul_nonpos_right hf hpos
    linarith
  · intro hc μw hm
    apply corollary_1_1_refute_passive_janssen hφ hR hρ hm
    rw [hc] at hf
    convert hf using 1
    ring

/-- The base of a mound lies on its frontier wherever its height is positive. -/
theorem mound_base_in_frontier {B : Set Vec2} {f : Vec2 → ℝ}
    (hf : ∀ p ∈ B, 0 < f p) :
    graphParam (fun _ => 0) '' B ⊆ frontier (moundDomain B f) := by
  rintro _ ⟨p,hp,rfl⟩
  have he : ∀ z, horiz (mkVec3 p z) = p := by
    intro z; ext j; fin_cases j <;> rfl
  have hc : Continuous (fun z : ℝ => mkVec3 p z) := by unfold mkVec3; fun_prop
  constructor
  · have hl : Tendsto (fun z => mkVec3 p z) (𝓝[>] (0 : ℝ)) (𝓝 (graphParam (fun _ => 0) p)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT (hf p hp)] with z hz
    show mkVec3 p z ∈ moundDomain B f
    unfold moundDomain
    simp only [mem_ofPred_eq,he]
    exact ⟨hp,hz.1,hz.2⟩
  · intro hi
    exact lt_irrefl (0 : ℝ) (interior_subset hi).2.1

/-- The unstressed part of the boundary can be taken to be the complement
of the flat base in the physical surface measure. -/
theorem boundaryArea_moundDomain {B : Set Vec2} {f : Vec2 → ℝ}
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hf : ∀ p ∈ B, 0 < f p) :
    boundaryArea (moundDomain B f) = moundBaseMeasure B +
      (boundaryArea (moundDomain B f)).restrict (graphParam (fun _ => 0) '' B)ᶜ := by
  have hm := (measurableEmbedding_graphParam (measurable_const (a := (0 : ℝ)))).measurableSet_image.mpr hB
  have he := Measure.restrict_add_restrict_compl (μ := boundaryArea (moundDomain B f)) hm
  have hb : (boundaryArea (moundDomain B f)).restrict (graphParam (fun _ => 0) '' B) =
      moundBaseMeasure B := by
    unfold boundaryArea
    rw [Measure.restrict_restrict_of_subset (mound_base_in_frontier hf)]
    exact ha.horizontal hB 0
  rw [hb] at he
  exact he.symm


/-- Nonvanishing wall pressure and full slip constrain the wall angle.
Here the pressure sign and bulk shear bound come from the weak trace. -/
theorem hopper_mobilization_angle {Z0 α δ : ℝ} {b : Vec3 → Vec3}
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hδ : 0 ≤ δ ∧ δ < Real.pi / 2)
    (h : HDivTraction (hopperDomain Z0 H α) σ b t)
    (hy : YieldField (hopperDomain Z0 H α) σ φ 0)
    (hm : ∀ᵐ x ∂hopperWallArea Z0 H α, dotProduct (hopperWallTangent α x) (t x) =
      Real.tan δ * dotProduct (hopperWallNormal α x) (t x))
    (hne : ¬ ∀ᵐ x ∂hopperWallArea Z0 H α, dotProduct (hopperWallNormal α x) (t x) = 0) :
    δ ≤ φ := by
  have hw := hopperWallArea_geometry Z0 H α
  have hb := h.body (boundaryArea_hopperDomain ha hH hHZ hα)
  have ht := hopper_wall_trace hb hHZ hα hφ hy.zero hw
  by_contra! hlt
  have htan := Real.strictMonoOn_tan
    (show φ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos,hφ.1],hφ.2⟩)
    (show δ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos,hδ.1],hδ.2⟩) hlt
  apply hne
  filter_upwards [ht,hm,hw] with x hx hmob hgeo
  have hr : 0 < vec2Norm (horiz x) := by
    rw [hgeo.2]
    exact mul_pos (sub_pos.mpr (hgeo.1.trans_lt hHZ)) (tan_pos_of_mem_Ioo hα)
  have hh := hx.2
  rw [hopper_wall_shear_norm α hr] at hh
  have hle := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hh
  rw [hmob,mul_comm (Real.tan δ)] at hle
  by_contra hz
  exact (mul_lt_mul_of_pos_left htan (hx.1.lt_of_ne (Ne.symm hz))).not_ge hle

/-- The analogous automatic restriction on a vertical piecewise smooth wall. -/
theorem column_mobilization_bound {D : Set Vec2} {μw : ℝ} {ν : Measure Vec2}
    {n : Vec2 → Vec2} {b : Vec3 → Vec3}
    (ha : SatisfiesGraphAreaFormula euclideanArea) (hD : IsOpen D)
    (hfr : volume (frontier D) = 0) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall D H) = siloWallMeasure ν H)
    (hc : PlanarDefiningFunctions D ν n)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (h : HDivTraction (siloDomain D H) σ b t)
    (hy : YieldField (siloDomain D H) σ φ 0)
    (hm : ∀ᵐ pz ∂wallArea ν H, t (mkVec3 pz.1 pz.2) 2 = μw * wallPressure n t pz)
    (hne : ¬ ∀ᵐ pz ∂wallArea ν H, wallPressure n t pz = 0) :
    μw ≤ Real.tan φ := by
  have hb := h.body (boundaryArea_siloDomain ha hD hfr hH hw)
  have ht := trace_silo_wall hb hφ hy.zero (WallCharts.of_planar hc H)
  by_contra! hlt
  apply hne
  filter_upwards [ht,hm] with pz hx he
  have hh := hx.2.2
  unfold wallShear at hh
  have hle := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hh
  rw [he,mul_comm μw] at hle
  by_contra hz
  exact (mul_lt_mul_of_pos_left hlt (hx.2.1.lt_of_ne (Ne.symm hz))).not_ge hle

end GranularArching
