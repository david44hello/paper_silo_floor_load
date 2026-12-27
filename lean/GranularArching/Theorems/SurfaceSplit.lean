-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.PhysicalTrace
public import GranularArching.Theorems.Roof
public import GranularArching.Theorems.Outlet
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Surface area on a truncated cone and a vertical column

The two horizontal faces include their rims in the topological decomposition.
The graph area formula then removes the rims from the measures of the faces.
The lateral measure is the restriction of Euclidean area to the open range of
depths. Only its identification with perimeter times depth for a column
requires a separate product area formula.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

set_option autoImplicit false

namespace GranularArching

variable {R Z0 H α : ℝ}

/-! ## Circular sections in Cartesian coordinates -/

lemma disk_open (R : ℝ) : IsOpen (disk2 R) := by
  have hc : Continuous vec2NormSq := by unfold vec2NormSq dotProduct; fun_prop
  exact isOpen_lt hc continuous_const

private abbrev diskCoordinates : Vec2 ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph

private lemma diskCoordinates_norm (p : Vec2) : ‖diskCoordinates p‖ = vec2Norm p := by
  change ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (vec2NormSq p)
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  congr 1
  simp [vec2NormSq, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq]

private lemma disk_preimage (hR : 0 < R) :
    disk2 R = diskCoordinates ⁻¹' Metric.ball 0 R := by
  ext p
  rw [mem_preimage, Metric.mem_ball, dist_zero_right, diskCoordinates_norm]
  exact (Real.sqrt_lt' hR).symm

lemma mem_closure_disk2 (hR : 0 < R) {p : Vec2} :
    p ∈ closure (disk2 R) ↔ vec2Norm p ≤ R := by
  rw [disk_preimage hR, ← diskCoordinates.preimage_closure, closure_ball _ hR.ne',
    mem_preimage, Metric.mem_closedBall, dist_zero_right, diskCoordinates_norm]

lemma mem_frontier_disk2 (hR : 0 < R) {p : Vec2} :
    p ∈ frontier (disk2 R) ↔ vec2Norm p = R := by
  rw [disk_preimage hR, ← diskCoordinates.preimage_frontier, frontier_ball _ hR.ne',
    mem_preimage, Metric.mem_sphere, dist_zero_right, diskCoordinates_norm]

lemma disk_frontier_null (hR : 0 < R) : volume (frontier (disk2 R)) = 0 := by
  rw [disk_preimage hR, ← diskCoordinates.preimage_frontier, frontier_ball _ hR.ne']
  exact ((PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (Metric.isClosed_sphere.measurableSet.nullMeasurableSet)).trans
      (Measure.addHaar_sphere volume _ _)

lemma disk_ne_univ (hR : 0 < R) : disk2 R ≠ univ := by
  intro he
  have hm := volume_disk2 hR.le
  rw [he, volume_pi, Measure.pi_univ, Fin.prod_univ_two] at hm
  simp at hm

/-! ## Horizontal faces -/

/-- The area of a horizontal graph is the planar measure transported to that height. -/
theorem SatisfiesGraphAreaFormula.horizontal {ν : Measure Vec3}
    (ha : SatisfiesGraphAreaFormula ν) {D : Set Vec2} (hD : MeasurableSet D) (z : ℝ) :
    ν.restrict (graphParam (fun _ => z) '' D) = siloBotMeasure D z := by
  have hd : ∀ᵐ p ∂volume.restrict D, DifferentiableAt ℝ (fun _ => z) p :=
    Eventually.of_forall fun _ => differentiableAt_const _
  have hj : ∀ᵐ p ∂volume.restrict D, graphJacobian (fun _ => z) p = 1 := by
    apply Eventually.of_forall
    intro p
    simp [graphJacobian, horizontalGradient, vec2NormSq]
  rw [ha _ _ hD ⟨_, LipschitzWith.const z⟩, graphAreaMeasure_of_ae_const hd hj,
    ENNReal.ofReal_one, one_smul]
  rfl

/-- A planar null frontier lifts to a null rim at every height. -/
theorem SatisfiesGraphAreaFormula.rim_null {ν : Measure Vec3}
    (ha : SatisfiesGraphAreaFormula ν) {D : Set Vec2} (hfr : volume (frontier D) = 0)
    (z : ℝ) : ν (graphParam (fun _ => z) '' frontier D) = 0 := by
  rw [← Measure.restrict_eq_zero, ha.horizontal isClosed_frontier.measurableSet,
    siloBotMeasure, Measure.restrict_eq_zero.mpr hfr, Measure.map_zero]

private lemma horizontal_closure {ν : Measure Vec3} (ha : SatisfiesGraphAreaFormula ν)
    {D : Set Vec2} (hfr : volume (frontier D) = 0) (z : ℝ) :
    ν.restrict (graphParam (fun _ => z) '' closure D) = siloBotMeasure D z := by
  rw [ha.horizontal isClosed_closure.measurableSet, siloBotMeasure,
    Measure.restrict_congr_set (closure_ae_eq_of_null_frontier hfr)]
  rfl

/-! ## Solids with open horizontal sections -/

private lemma horiz_at_depth (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

private lemma at_depth_horiz (x : Vec3) : mkVec3 (horiz x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

private lemma continuous_horizontal : Continuous horiz := by unfold horiz; fun_prop

/-- First approach an end depth along a vertical line through an interior point
of that section. Then take the horizontal closure at the fixed depth. -/
private theorem closure_sections (D : ℝ → Set Vec2) (hH : 0 < H)
    (ho : IsOpen {x : Vec3 | horiz x ∈ D (x 2)})
    (hc : IsClosed {x : Vec3 | horiz x ∈ closure (D (x 2)) ∧ x 2 ∈ Icc 0 H}) :
    closure ({x : Vec3 | horiz x ∈ D (x 2)} ∩ {x | x 2 ∈ Ioo 0 H}) =
      {x : Vec3 | horiz x ∈ closure (D (x 2)) ∧ x 2 ∈ Icc 0 H} := by
  let A := {x : Vec3 | horiz x ∈ D (x 2)}
  let T := {x : Vec3 | x 2 ∈ Ioo 0 H}
  refine Subset.antisymm (closure_minimal (fun _ hx =>
    ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩) hc) ?_
  rintro x ⟨hp, hz⟩
  have ht (p : Vec2) : mkVec3 p (x 2) ∈ closure T := by
    have hv : Continuous (mkVec3 p) := by unfold mkVec3; fun_prop
    have hi : Ioo 0 H ⊆ mkVec3 p ⁻¹' closure T := fun _ h => subset_closure h
    rw [← closure_Ioo hH.ne] at hz
    exact closure_minimal hi (isClosed_closure.preimage hv) hz
  have hi : D (x 2) ⊆ (fun p => mkVec3 p (x 2)) ⁻¹' closure (A ∩ T) := by
    intro p h
    refine ho.inter_closure ⟨?_, ht p⟩
    change horiz (mkVec3 p (x 2)) ∈ D (x 2)
    rwa [horiz_at_depth]
  have hh : Continuous (fun p => mkVec3 p (x 2)) := by unfold mkVec3; fun_prop
  have hm : mkVec3 (horiz x) (x 2) ∈ closure (A ∩ T) :=
    closure_minimal hi (isClosed_closure.preimage hh) hp
  rwa [at_depth_horiz] at hm

private theorem frontier_sections (D : ℝ → Set Vec2) (hH : 0 < H)
    (hD : ∀ z, IsOpen (D z))
    (ho : IsOpen {x : Vec3 | horiz x ∈ D (x 2)})
    (hc : IsClosed {x : Vec3 | horiz x ∈ closure (D (x 2)) ∧ x 2 ∈ Icc 0 H}) :
    frontier ({x : Vec3 | horiz x ∈ D (x 2)} ∩ {x | x 2 ∈ Ioo 0 H}) =
      (graphParam (fun _ => 0) '' closure (D 0) ∪ graphParam (fun _ => H) '' closure (D H)) ∪
        {x | x 2 ∈ Ioo 0 H ∧ horiz x ∈ frontier (D (x 2))} := by
  have ht : IsOpen {x : Vec3 | x 2 ∈ Ioo 0 H} := isOpen_Ioo.preimage (continuous_apply _)
  rw [(ho.inter ht).frontier_eq, closure_sections D hH ho hc]
  ext x
  constructor
  · rintro ⟨⟨hp, h0, h1⟩, hn⟩
    rcases h0.eq_or_lt with e | h0
    · exact Or.inl (Or.inl ⟨horiz x, by rw [e]; exact hp,
        by rw [graphParam, e, at_depth_horiz]⟩)
    rcases h1.eq_or_lt with e | h1
    · exact Or.inl (Or.inr ⟨horiz x, by rw [← e]; exact hp,
        by rw [graphParam, ← e, at_depth_horiz]⟩)
    refine Or.inr ⟨⟨h0, h1⟩, ?_⟩
    rw [(hD _).frontier_eq]
    exact ⟨hp, fun h => hn ⟨h, h0, h1⟩⟩
  · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨hz, hp⟩)
    · refine ⟨⟨?_, le_rfl, hH.le⟩, fun h => lt_irrefl 0 h.2.1⟩
      change horiz (mkVec3 p 0) ∈ closure (D 0)
      rwa [horiz_at_depth]
    · refine ⟨⟨?_, hH.le, le_rfl⟩, fun h => lt_irrefl H h.2.2⟩
      change horiz (mkVec3 p H) ∈ closure (D H)
      rwa [horiz_at_depth]
    · rw [(hD _).frontier_eq] at hp
      exact ⟨⟨hp.1, hz.1.le, hz.2.le⟩, fun h => hp.2 h.1⟩

/-- The two closed faces and the wall are pairwise disjoint because wall
depths lie strictly between the faces. -/
private theorem area_of_frontier {Ω W : Set Vec3} {D₀ D₁ : Set Vec2}
    (ha : SatisfiesGraphAreaFormula euclideanArea) (hH : 0 < H)
    (h₀ : volume (frontier D₀) = 0) (h₁ : volume (frontier D₁) = 0)
    (hw : ∀ x ∈ W, x 2 ∈ Ioo 0 H)
    (hf : frontier Ω =
      (graphParam (fun _ => 0) '' closure D₀ ∪ graphParam (fun _ => H) '' closure D₁) ∪ W) :
    boundaryArea Ω = siloTopMeasure D₀ + siloBotMeasure D₁ H + euclideanArea.restrict W := by
  have hm (D : Set Vec2) (z : ℝ) : MeasurableSet (graphParam (fun _ => z) '' closure D) :=
    (measurableEmbedding_graphParam measurable_const).measurableSet_image.mpr
      isClosed_closure.measurableSet
  have hd : Disjoint (graphParam (fun _ => 0) '' closure D₀)
      (graphParam (fun _ => H) '' closure D₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, _, rfl⟩ ⟨q, _, he⟩
    exact hH.ne' (congrFun he 2)
  have hdw : Disjoint
      (graphParam (fun _ => 0) '' closure D₀ ∪ graphParam (fun _ => H) '' closure D₁) W := by
    rw [Set.disjoint_left]
    rintro _ (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) hx
    · exact lt_irrefl 0 (hw _ hx).1
    · exact lt_irrefl H (hw _ hx).2
  rw [boundaryArea, hf, Measure.restrict_union' hdw ((hm _ _).union (hm _ _)),
    Measure.restrict_union' hd (hm _ _), horizontal_closure ha h₀, horizontal_closure ha h₁]
  rfl

/-! ## Converging conical hopper -/

/-- The sloping face, excluding the two circular rims. -/
def hopperWall (Z0 H α : ℝ) : Set Vec3 :=
  {x | x 2 ∈ Ioo 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2)}

/-- Physical area on the sloping face. -/
def hopperWallArea (Z0 H α : ℝ) : Measure Vec3 :=
  euclideanArea.restrict (hopperWall Z0 H α)

private lemma continuous_radius : Continuous (fun x : Vec3 => vec2Norm (horiz x)) := by
  unfold vec2Norm vec2NormSq dotProduct horiz
  fun_prop

private lemma continuous_hopperRadius (Z0 α : ℝ) :
    Continuous (fun x : Vec3 => hopperRadius Z0 α (x 2)) := by
  unfold hopperRadius
  fun_prop

lemma measurableSet_hopperWall (Z0 H α : ℝ) : MeasurableSet (hopperWall Z0 H α) :=
  (measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
    (isClosed_eq continuous_radius (continuous_hopperRadius Z0 α)).measurableSet

theorem hopperWallArea_supported (Z0 H α : ℝ) :
    ∀ᵐ x ∂hopperWallArea Z0 H α,
      x 2 ∈ Ioo 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2) :=
  ae_restrict_mem (measurableSet_hopperWall Z0 H α)

/-- The depth and radius hypotheses in the outlet estimates. -/
theorem hopperWallArea_geometry (Z0 H α : ℝ) :
    ∀ᵐ x ∂hopperWallArea Z0 H α,
      x 2 ≤ H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2) :=
  (hopperWallArea_supported Z0 H α).mono fun _ hx => ⟨hx.1.2.le, hx.2⟩

/-- The topological support can include the rims. -/
theorem support_hopperWallArea_subset (Z0 H α : ℝ) :
    (hopperWallArea Z0 H α).support ⊆
      {x | x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2)} :=
  Measure.support_subset_of_isClosed ((isClosed_Icc.preimage (continuous_apply 2)).inter
    (isClosed_eq continuous_radius (continuous_hopperRadius Z0 α)))
    ((hopperWallArea_supported Z0 H α).mono fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩)

private lemma radius_pos_at_depth (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2)
    {z : ℝ} (hz : z ≤ H) : 0 < hopperRadius Z0 α z :=
  mul_pos (sub_pos.mpr (hz.trans_lt hHZ)) (tan_pos_of_mem_Ioo hα)

/-- Both end disks are closed here. The wall uses only intermediate depths. -/
theorem frontier_hopperDomain (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) :
    frontier (hopperDomain Z0 H α) =
      (graphParam (fun _ => 0) '' closure (disk2 (hopperRadius Z0 α 0)) ∪
        graphParam (fun _ => H) '' closure (disk2 (hopperRadius Z0 α H))) ∪
        hopperWall Z0 H α := by
  let D := fun z => disk2 (hopperRadius Z0 α z)
  have he : hopperDomain Z0 H α =
      {x : Vec3 | horiz x ∈ D (x 2)} ∩ {x | x 2 ∈ Ioo 0 H} := by
    ext x
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  have ho : IsOpen {x : Vec3 | horiz x ∈ D (x 2)} := by
    have hr : Continuous (fun x : Vec3 => vec2NormSq (horiz x)) := by
      unfold vec2NormSq dotProduct horiz
      fun_prop
    exact isOpen_lt hr ((continuous_hopperRadius Z0 α).pow 2)
  have hc : IsClosed {x : Vec3 | horiz x ∈ closure (D (x 2)) ∧ x 2 ∈ Icc 0 H} := by
    have hs : {x : Vec3 | horiz x ∈ closure (D (x 2)) ∧ x 2 ∈ Icc 0 H} =
        {x | vec2Norm (horiz x) ≤ hopperRadius Z0 α (x 2)} ∩ {x | x 2 ∈ Icc 0 H} := by
      ext x
      exact and_congr_left fun hz => mem_closure_disk2 (radius_pos_at_depth hHZ hα hz.2)
    rw [hs]
    exact (isClosed_le continuous_radius (continuous_hopperRadius Z0 α)).inter
      (isClosed_Icc.preimage (continuous_apply _))
  rw [he, frontier_sections D hH (fun _ => disk_open _) ho hc]
  have hw : {x : Vec3 | x 2 ∈ Ioo 0 H ∧ horiz x ∈ frontier (D (x 2))} = hopperWall Z0 H α := by
    ext x
    exact and_congr_right fun hz => mem_frontier_disk2 (radius_pos_at_depth hHZ hα hz.2.le)
  rw [hw]

/-- The two planar measures and the actual conical area sum to the physical
boundary area. No wall parametrization or wall measure is assumed. -/
theorem boundaryArea_hopperDomain (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2) :
    boundaryArea (hopperDomain Z0 H α) =
      hopperBoundaryMeasure Z0 H α (hopperWallArea Z0 H α) :=
  area_of_frontier ha hH (disk_frontier_null (radius_pos_at_depth hHZ hα hH.le))
    (disk_frontier_null (radius_pos_at_depth hHZ hα le_rfl)) (fun _ hx => hx.1)
    (frontier_hopperDomain hH hHZ hα)

/-- Restricting the weak trace measure to the wall gives exactly its area. -/
theorem restrict_boundaryArea_hopperWall (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) :
    (boundaryArea (hopperDomain Z0 H α)).restrict (hopperWall Z0 H α) =
      hopperWallArea Z0 H α := by
  apply Measure.restrict_restrict_of_subset
  rw [frontier_hopperDomain hH hHZ hα]
  exact subset_union_right

theorem hopperWallArea_le_boundaryArea (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) :
    hopperWallArea Z0 H α ≤ boundaryArea (hopperDomain Z0 H α) := by
  rw [← restrict_boundaryArea_hopperWall hH hHZ hα]
  exact Measure.restrict_le_self

theorem hopperWallArea_ae_frontier (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) :
    ∀ᵐ x ∂hopperWallArea Z0 H α, x ∈ frontier (hopperDomain Z0 H α) :=
  (boundaryArea_supported _).filter_mono (ae_mono (hopperWallArea_le_boundaryArea hH hHZ hα))

/-! ## Area density and support on the cone -/

/-- The projection of the wall is the sloping part of the distance graph
on the larger disk. Depth on this annulus is distance divided by tan α. -/
theorem hopperWall_eq_graph (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) :
    let D := disk2 (hopperRadius Z0 α 0)
    hopperWall Z0 H α = graphParam (eikonalHeight D H α) '' eikonalRoofProj D H α := by
  intro D
  have ht := tan_pos_of_mem_Ioo hα
  have hr := radius_pos_at_depth hHZ hα hH.le
  apply Subset.antisymm
  · rintro x ⟨⟨h0, h1⟩, he⟩
    have hp : horiz x ∈ D := by
      apply (Real.sqrt_lt' hr).mp
      change vec2Norm (horiz x) < hopperRadius Z0 α 0
      rw [he]
      exact mul_lt_mul_of_pos_right (sub_lt_sub_left h0 Z0) ht
    have hd : distBoundary D (horiz x) = x 2 * Real.tan α := by
      rw [distBoundary_disk2 hr hp, he, hopperRadius, hopperRadius]
      ring
    refine ⟨horiz x, ⟨hp, by rw [hd]; exact mul_lt_mul_of_pos_right h1 ht⟩, ?_⟩
    rw [graphParam, eikonalHeight, hd, mul_div_cancel_right₀ _ ht.ne',
      min_eq_right h1.le, at_depth_horiz]
  · rintro _ ⟨p, ⟨hp, hd⟩, rfl⟩
    have hlt := (div_lt_iff₀ ht).mpr hd
    have hpos := (exists_nearest_frontier (disk_open _) (disk_ne_univ hr) hp).1
    rw [graphParam, eikonalHeight, min_eq_right hlt.le]
    refine ⟨⟨div_pos hpos ht, hlt⟩, ?_⟩
    change vec2Norm (horiz (mkVec3 p _)) = hopperRadius Z0 α (distBoundary D p / Real.tan α)
    rw [horiz_at_depth, hopperRadius, sub_mul, div_mul_cancel₀ _ ht.ne',
      distBoundary_disk2 hr hp, hopperRadius, sub_zero, sub_sub_cancel]

private lemma lipschitz_height (D : Set Vec2) (H α : ℝ) :
    ∃ K, LipschitzWith K (eikonalHeight D H α) := by
  obtain ⟨_, hl⟩ := lipschitz_eikonalElevation D H α
  simpa [eikonalElevation] using
    (show ∃ K, LipschitzWith K (fun p => H - eikonalElevation D H α p) from
      ⟨_, (LipschitzWith.const H).sub hl⟩)

/-- Reflection of the roof reverses the horizontal gradient and preserves
the graph Jacobian. This gives the surface density csc α on the annulus. -/
theorem hopperWallArea_eq_map (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2) :
    let D := disk2 (hopperRadius Z0 α 0)
    hopperWallArea Z0 H α =
      (ENNReal.ofReal (1 / Real.sin α) • volume.restrict (eikonalRoofProj D H α)).map
        (graphParam (eikonalHeight D H α)) := by
  intro D
  have ho : IsOpen D := disk_open _
  have hg := ae_eikonalElevation_geometry (H := H) ho
    (disk_ne_univ (radius_pos_at_depth hHZ hα hH.le)) hα
  have href : eikonalHeight D H α = fun p => H - eikonalElevation D H α p := by
    ext p
    simp [eikonalElevation]
  rw [hopperWallArea, hopperWall_eq_graph hH hHZ hα,
    ha _ _ (measurableSet_eikonalRoofProj ho H α) (lipschitz_height D H α)]
  apply graphAreaMeasure_of_ae_const
  · filter_upwards [hg] with p hp
    rw [href]
    exact hp.1.const_sub H
  · filter_upwards [hg] with p hp
    have he : horizontalGradient (eikonalHeight D H α) p =
        -horizontalGradient (eikonalElevation D H α) p := by
      ext i
      rw [href]
      simp [horizontalGradient, (hp.1.hasFDerivAt.const_sub H).fderiv]
    rw [← hp.2.2.1, graphJacobian, he, vec2NormSq, neg_dotProduct, dotProduct_neg, neg_neg]
    rfl

private lemma finite_disk (hR : 0 < R) : IsFiniteMeasure (volume.restrict (disk2 R)) :=
  isFiniteMeasure_restrict.mpr (by rw [volume_disk2 hR.le]; exact ENNReal.ofReal_ne_top)

theorem hopperWallArea_finite (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2) :
    IsFiniteMeasure (hopperWallArea Z0 H α) := by
  let D := disk2 (hopperRadius Z0 α 0)
  have : IsFiniteMeasure (volume.restrict D) := finite_disk (radius_pos_at_depth hHZ hα hH.le)
  have : IsFiniteMeasure (volume.restrict (eikonalRoofProj D H α)) :=
    isFiniteMeasure_of_le (volume.restrict D) (volume.restrict_mono_set fun _ hp => hp.1)
  have := (volume.restrict (eikonalRoofProj D H α)).smul_finite
    (ENNReal.ofReal_ne_top (r := 1 / Real.sin α))
  rw [hopperWallArea_eq_map ha hH hHZ hα]
  infer_instance

/-- The geometric assumptions alone imply finiteness of the trace measure. -/
theorem boundaryArea_hopperDomain_finite (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2) :
    IsFiniteMeasure (boundaryArea (hopperDomain Z0 H α)) := by
  have := finite_disk (radius_pos_at_depth hHZ hα hH.le)
  have := finite_disk (radius_pos_at_depth hHZ hα le_rfl)
  have := hopperWallArea_finite ha hH hHZ hα
  rw [boundaryArea_hopperDomain ha hH hHZ hα, hopperBoundaryMeasure, siloTopMeasure, siloBotMeasure]
  infer_instance

private lemma wall_subset_support (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2) :
    hopperWall Z0 H α ⊆ (hopperWallArea Z0 H α).support := by
  let D := disk2 (hopperRadius Z0 α 0)
  have ho : IsOpen (eikonalRoofProj D H α) :=
    (disk_open _).inter (isOpen_lt (continuous_distBoundary D) continuous_const)
  obtain ⟨_, hl⟩ := lipschitz_height D H α
  have hc : Continuous (graphParam (eikonalHeight D H α)) := by
    have := hl.continuous
    unfold graphParam mkVec3
    fun_prop
  rw [hopperWall_eq_graph hH hHZ hα, hopperWallArea_eq_map ha hH hHZ hα,
    Measure.support_eq_forall_isOpen]
  rintro _ ⟨p, hp, rfl⟩ U hx hU
  rw [Measure.map_apply hc.measurable hU.measurableSet, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hU.preimage hc).measurableSet]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos one_pos (sin_pos_of_mem_Ioo hα))).ne'
    (((hU.preimage hc).inter ho).measure_pos volume ⟨p, hx, hp⟩).ne'

private lemma radius_smul {a : ℝ} (ha : 0 ≤ a) (p : Vec2) :
    vec2Norm (a • p) = a * vec2Norm p := by
  unfold vec2Norm vec2NormSq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

/-- Every neighborhood of a rim point has positive wall area, even though
each rim has area zero. Approach the rim along a generator of the cone. -/
theorem support_hopperWallArea (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2) :
    (hopperWallArea Z0 H α).support =
      {x | x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2)} := by
  refine Subset.antisymm (support_hopperWallArea_subset _ _ _) ?_
  rintro x ⟨hz, he⟩
  have hr : 0 < vec2Norm (horiz x) := he.symm ▸ radius_pos_at_depth hHZ hα hz.2
  let γ := fun z => mkVec3 ((hopperRadius Z0 α z / vec2Norm (horiz x)) • horiz x) z
  have hc : Continuous γ := by unfold γ mkVec3 hopperRadius; fun_prop
  have hi : Ioo 0 H ⊆ γ ⁻¹' (hopperWallArea Z0 H α).support := by
    intro z h
    apply wall_subset_support ha hH hHZ hα
    refine ⟨h, ?_⟩
    change vec2Norm (horiz (γ z)) = hopperRadius Z0 α z
    dsimp only [γ]
    rw [horiz_at_depth,
      radius_smul (div_pos (radius_pos_at_depth hHZ hα h.2.le) hr).le,
      div_mul_cancel₀ _ hr.ne']
  have hγ : γ (x 2) = x := by
    dsimp only [γ]
    rw [← he, div_self hr.ne', one_smul, at_depth_horiz]
  rw [← closure_Ioo hH.ne] at hz
  have hx : γ (x 2) ∈ (hopperWallArea Z0 H α).support :=
    closure_minimal hi (Measure.isClosed_support.preimage hc) hz
  rwa [hγ] at hx

/-! ## Vertical column -/

variable {D : Set Vec2} {ν : Measure Vec2}

/-- Lateral face of the column with the top and bottom rims removed. -/
def siloWall (D : Set Vec2) (H : ℝ) : Set Vec3 :=
  {x | x 2 ∈ Ioo 0 H ∧ horiz x ∈ frontier D}

lemma measurableSet_siloWall (D : Set Vec2) (H : ℝ) : MeasurableSet (siloWall D H) :=
  (measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
    (isClosed_frontier.preimage continuous_horizontal).measurableSet

theorem frontier_siloDomain (hD : IsOpen D) (hH : 0 < H) :
    frontier (siloDomain D H) =
      (graphParam (fun _ => 0) '' closure D ∪ graphParam (fun _ => H) '' closure D) ∪
        siloWall D H :=
  frontier_sections (fun _ => D) hH (fun _ => hD) (hD.preimage continuous_horizontal)
    ((isClosed_closure.preimage continuous_horizontal).inter
      (isClosed_Icc.preimage (continuous_apply 2)))

/-- The graph formula alone identifies the two horizontal terms. -/
theorem boundaryArea_siloDomain_split (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hD : IsOpen D) (hfr : volume (frontier D) = 0) (hH : 0 < H) :
    boundaryArea (siloDomain D H) =
      siloTopMeasure D + siloBotMeasure D H + euclideanArea.restrict (siloWall D H) :=
  area_of_frontier ha hH hfr hfr (fun _ hx => hx.1) (frontier_siloDomain hD hH)

/-- The product area formula is required only on the lateral face. In
`siloWallMeasure`, perimeter times Lebesgue measure on `(0,H)` is pushed
forward by `(p,z) ↦ mkVec3 p z`. -/
theorem boundaryArea_siloDomain (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hD : IsOpen D) (hfr : volume (frontier D) = 0) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall D H) = siloWallMeasure ν H) :
    boundaryArea (siloDomain D H) = siloBoundaryMeasure D ν H := by
  rw [boundaryArea_siloDomain_split ha hD hfr hH, hw, siloBoundaryMeasure]

/-- For a positive height the wall formula already forces the perimeter
measure to be carried by the planar frontier. -/
theorem siloWall_perimeter_supported (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall D H) = siloWallMeasure ν H) :
    ∀ᵐ p ∂ν, p ∈ frontier D := by
  have h : ∀ᵐ x ∂siloWallMeasure ν H, x ∈ siloWall D H := by
    rw [← hw]
    exact ae_restrict_mem (measurableSet_siloWall D H)
  have hp := ae_of_ae_map (μ := wallArea ν H) measurable_mkVec3_prod.aemeasurable h
  have : (ae (volume.restrict (Ioo 0 H))).NeBot :=
    ae_restrict_neBot.mpr (by rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hH).ne')
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with p hsec
  obtain ⟨z, hz⟩ := hsec.exists
  simpa only [horiz_at_depth] using hz.2

end GranularArching
