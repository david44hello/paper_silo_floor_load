-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.ColumnExample
public import GranularArching.Theorems.Continuum
public import GranularArching.Theorems.SurfaceSplit

/-!
# A hydrostatic square column with physical surface traction

Test the translated cube balance in a single row to obtain the scalar normal
functional. The four open sides have affine defining functions. This gives a
gravity-loaded example of the effective wall branch of `continuum_silo`.

`physical_two_sided` separates the comparison from the area identity.
`physical_family` needs only the scalar normalization of Euclidean area on
one horizontal unit square. Haar uniqueness and Euclidean isometries give
the measures of all six faces. The full graph formula also implies this
normalization by `horizontalArea_of_graph` and `horizontalArea_iff_unit`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GranularArching.ColumnExample

theorem square_open : IsOpen square :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem domain_open : IsOpen (siloDomain square 1) :=
  (square_open.preimage (show Continuous horiz by unfold horiz; fun_prop)).inter
    (isOpen_Ioo.preimage (continuous_apply 2))

private theorem domain_bounded : Bornology.IsBounded (siloDomain square 1) := by
  refine (isCompact_Icc (a := (![-1/2, -1/2, 0] : Vec3)) (b := ![1/2, 1/2, 1])).isBounded.subset ?_
  intro x hx
  have h₀ : x 0 ∈ Ioo (-1/2 : ℝ) (1/2) := hx.1 0 (mem_univ _)
  have h₁ : x 1 ∈ Ioo (-1/2 : ℝ) (1/2) := hx.1 1 (mem_univ _)
  constructor
  · intro i
    fin_cases i
    · exact h₀.1.le
    · exact h₁.1.le
    · exact hx.2.1.le
  · intro i
    fin_cases i
    · exact h₀.2.le
    · exact h₁.2.le
    · exact hx.2.2.le

/-! ## Scalar normal functional -/

private theorem test_row (u : Vec3 → ℝ) (i : Fin 3) (x : Vec3) (A : Mat3) :
    frobInner (gradVec (fun y => Pi.single i (u y)) x) A =
      dotProduct (levelGrad u x) (A i) := by
  unfold frobInner
  rw [Finset.sum_eq_single i]
  · simp [gradVec, dotProduct, levelGrad]
  · intro j _ hji
    simp [gradVec, Pi.single_eq_of_ne hji]
  · simp

private theorem pairing_of_balance {Ω : Set Vec3} {σ : Vec3 → Mat3} {b t : Vec3 → Vec3}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : Body Ω (boundaryArea Ω) σ b t) : RepresentsNormal Ω σ b t := by
  intro U hU hsub u hu i
  have hc := hb.isCompact_closure
  have mul_int {f g : Vec3 → ℝ} (hf : ContinuousOn f (closure Ω))
      (hg : IntegrableOn g Ω volume) : IntegrableOn (fun x => f x * g x) Ω volume := by
    obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
    exact hg.bdd_mul ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet)
      (c := M) (ae_restrict_of_forall_mem ho.measurableSet fun x hx => hM x (subset_closure hx))
  have hv : ContDiffOn ℝ 1 (fun x => (Pi.single i (u x) : Vec3)) U := by
    apply contDiffOn_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hu
    · simp only [Pi.single_eq_of_ne hj]
      exact contDiffOn_const
  have he := h.gg U _ hU hsub hv
  have hd (a : ℝ) (v : Vec3) : dotProduct (Pi.single i a) v = a * v i := by
    simp [dotProduct, Pi.single_apply]
  simp only [hd, test_row] at he
  refine he (mul_int (hu.continuousOn.mono hsub) (h.force i)) ?_ ?_
  · exact integrable_finsetSum Finset.univ fun j _ =>
      mul_int (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).clm_apply
        (continuousOn_const (c := (Pi.single j 1 : Vec3)))) (h.stress i j)
  · obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
    exact (h.traction i).bdd_mul ((hu.continuousOn.mono
      (frontier_subset_closure.trans hsub)).aestronglyMeasurable isClosed_frontier.measurableSet)
      (c := M) ((boundaryArea_supported Ω).mono fun x hx => hM x (frontier_subset_closure hx))

/-- The physical trace for all affine pressures, independently of yield. -/
theorem hdiv (hs : boundaryArea (siloDomain square 1) = siloBoundaryMeasure square perimeter 1)
    (P w : ℝ) :
    HDivTraction (siloDomain square 1) (stress P w) (fun _ => w • eZ) (traction P w) := by
  have h := body P w
  rw [← hs] at h
  have hc := domain_bounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict (siloDomain square 1)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_lt_top_mono subset_closure hc.measure_lt_top
  refine ⟨domain_open, domain_bounded, h.finite, ?_, fun i => memLp_const _,
    h.traction, pairing_of_balance domain_open domain_bounded h⟩
  intro i j
  have hf : Continuous (fun x => stress P w x i j) :=
    (show Continuous (pressure P w) by unfold pressure; fun_prop).mul continuous_const
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem domain_open.measurableSet fun x hx => hM x (subset_closure hx))

/-! ## The four planar walls -/

private theorem open_sides :
    ∀ᵐ p ∂perimeter, ∃ (i : Fin 2) (a : ℝ), (a = 1 ∨ a = -1) ∧ p i = a / 2 ∧
      (∀ j, j ≠ i → p j ∈ Ioo (-1/2 : ℝ) (1/2)) ∧ normal p = a • Pi.single i 1 := by
  have hx (s : ℝ) : MeasurableEmbedding (sideX s) := by
    have hl : Function.LeftInverse (fun p : Vec2 => p 1 + 1/2) (sideX s) := by
      intro t
      simp [sideX, offset₂]
      ring
    exact (hl.isClosedEmbedding (by fun_prop) (by unfold sideX; fun_prop)).measurableEmbedding
  have hy (s : ℝ) : MeasurableEmbedding (sideY s) := by
    have hl : Function.LeftInverse (fun p : Vec2 => p 0 + 1/2) (sideY s) := by
      intro t
      simp [sideY, offset₂]
      ring
    exact (hl.isClosedEmbedding (by fun_prop) (by unfold sideY; fun_prop)).measurableEmbedding
  have ha : ∀ᵐ t ∂sideLength, -1/2 + t ∈ Ioo (-1/2 : ℝ) (1/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    constructor <;> linarith [ht.1, ht.2]
  simp only [perimeter, ae_add_measure_iff, (hx _).ae_map_iff, (hy _).ae_map_iff]
  refine ⟨⟨⟨ha.mono fun t ht => ⟨0,1,Or.inl rfl,?_,?_,?_⟩,
    ha.mono fun t ht => ⟨0,-1,Or.inr rfl,?_,?_,?_⟩⟩,
    ha.mono fun t ht => ⟨1,1,Or.inl rfl,?_,?_,?_⟩⟩,
    ha.mono fun t ht => ⟨1,-1,Or.inr rfl,?_,?_,?_⟩⟩
  all_goals
    first
    | solve | norm_num [sideX, sideY, offset₂]
    | solve | intro j hj; fin_cases j <;> first | exact ht | exact (hj rfl).elim
    | have h₀ : t ≠ 0 := by linarith [ht.1]
      have h₁ : -(1/2) + t ≠ 1/2 := by linarith [ht.2]
      ext j; fin_cases j <;> norm_num [normal, sideX, sideY, offset₂, h₀, h₁]

private def faceLevel (i : Fin 2) (a : ℝ) (p : Vec2) : ℝ := a * p i - 1/2

private theorem face_gradient (i : Fin 2) (a : ℝ) (p : Vec2) :
    horizontalGradient (faceLevel i a) p = a • Pi.single i 1 := by
  ext j
  unfold horizontalGradient faceLevel
  rw [(((hasFDerivAt_apply (𝕜 := ℝ) i p).const_mul a).sub_const (1/2)).fderiv]
  change a * ((Pi.single j 1 : Vec2) i) = a * ((Pi.single i 1 : Vec2) j)
  simp [Pi.single_apply, eq_comm]

/-- Affine defining functions on the four open sides with the prescribed
outward normals. The perimeter places no mass on their intersections. -/
theorem planar : PlanarDefiningFunctions square perimeter normal := by
  unfold PlanarDefiningFunctions
  filter_upwards [open_sides] with p ⟨i,a,ha,hpi,hother,_⟩
  let U : Set Vec2 := {q | 0 < a * q i ∧ ∀ j, j ≠ i → q j ∈ Ioo (-1/2 : ℝ) (1/2)}
  have hU : U ∈ 𝓝 p := by
    have hp : 0 < a * p i := by rw [hpi]; rcases ha with rfl | rfl <;> norm_num
    have ho : IsOpen {q : Vec2 | 0 < a * q i} := isOpen_lt continuous_const (by fun_prop)
    change ∀ᶠ q in 𝓝 p, 0 < a * q i ∧ ∀ j, j ≠ i → q j ∈ Ioo (-1/2 : ℝ) (1/2)
    refine Eventually.and (ho.mem_nhds hp) ?_
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · simp [hj]
    · exact ((continuous_apply j).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (hother j hj))).mono fun _ h _ => h
  refine ⟨U, hU, faceLevel i a, by unfold faceLevel; fun_prop, ?_, ?_, ?_⟩
  · rw [face_gradient]
    intro he
    have := congrFun he i
    rcases ha with rfl | rfl <;> simp at this
  · intro q hq _
    have h := hq i (mem_univ _)
    unfold faceLevel
    rcases ha with rfl | rfl <;> linarith [h.1,h.2]
  · filter_upwards [open_sides] with q ⟨k,b,hb,hqk,_,hn⟩
    rintro ⟨hpos,hin⟩
    have hki : k = i := by
      by_contra hne
      have hi := hin k hne
      rw [hqk] at hi
      rcases hb with rfl | rfl <;> norm_num at hi
    subst k
    rw [hqk] at hpos
    have hba : b = a := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at *
    subst b
    rw [planarLevelNormal, face_gradient, hn]
    rcases ha with rfl | rfl <;>
      norm_num [faceLevel, hqk, vec2Norm, vec2NormSq, dotProduct, Pi.single_apply]

/-! ## Comparison with gravity -/

theorem yield_field {P w φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hP : 0 ≤ P)
    (hw : 0 < w) : YieldField (siloDomain square 1) (stress P w) φ 0 := by
  left
  filter_upwards [ae_restrict_mem domain_open.measurableSet] with x hx
  simpa [InMohrCoulomb] using (admissible hφ hP hw hx).1

/-- The effective wall branch of the continuum comparison for a unit-depth
square column. The floor carries the surcharge plus the full weight for
every nonnegative floor coefficient, including the frictionless case. -/
theorem physical_two_sided
    (hs : boundaryArea (siloDomain square 1) = siloBoundaryMeasure square perimeter 1)
    {P ρ g φ μw : ℝ} (hP : 0 ≤ P) (hρ : 0 < ρ) (hg : 0 < g)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hsl : Real.tan φ < 2)
    (hμ : 0 ≤ μw) (he : min μw (Real.tan φ) ≤ 1/3) :
    let α := 2 * radius * K_plus φ (1/2)
    let lower := P * Real.exp (-α) + ρ * g * expQuot α 1
    let upper := P * Real.exp α + ρ * g * expQuotPos α 1
    let F := bottomForce square 1 (traction P (ρ * g))
    F = P + ρ * g ∧ 0 < F ∧ 0 < α ∧ lower ≤ F ∧ F ≤ upper ∧
    ∀ μb : ℝ, 0 ≤ μb →
      let eff := min μb (Real.tan φ)
      (1 / (1 + 1/2 * eff)) * lower ≤ F ∧ F ≤ (1 / (1 - 1/2 * eff)) * upper := by
  have hw := mul_pos hρ hg
  have ht := tan_pos_of_mem_Ioo hφ
  have hspec : radius * radius < 1 / Real.tan φ := by
    rw [radius_sq, lt_div_iff₀ ht]
    linarith
  obtain ⟨hQ,hF,hM,hB⟩ := loads P (ρ * g)
  have ha : volume.real square = 1 := by simp [Measure.real, area]
  have h := continuum_silo (ρ := ρ) (g := g) (n := normal)
    (hdiv hs P (ρ * g)) hs hφ zero_lt_one hw.le hμ (yield_field hφ hP hw)
    measurable_square (by simp [area]) radius_pos.le radial_bound (Or.inr ⟨rfl,planar⟩)
    (wall_friction hP hw hμ) (corner (le_min hμ ht.le) he) radius_pos.le hspec hM
  have hK := K_plus_pos hφ (mul_nonneg radius_pos.le radius_pos.le) hspec
  rw [radius_sq] at hK
  simp only [radius_sq, hQ, hB, ha, mul_zero, sub_zero, add_zero, mul_one] at h
  exact ⟨hF, hF.symm ▸ add_pos_of_nonneg_of_pos hP hw,
    mul_pos (mul_pos (by norm_num) radius_pos) hK, h.1, h.2.1,
    fun μb hb => h.2.2 μb hb (floor_friction hP hw hb)⟩

/-! ## Area of coordinate planes -/

/-- The only normalization needed below is the area of the plane at depth
zero, in Cartesian coordinates. -/
def HorizontalArea : Prop :=
  euclideanArea.restrict (range fun p => mkVec3 p 0) =
    (volume : Measure Vec2).map (fun p => mkVec3 p 0)

theorem horizontalArea_of_graph (ha : SatisfiesGraphAreaFormula euclideanArea) :
    HorizontalArea := by
  have h := ha.horizontal (D := univ) MeasurableSet.univ 0
  rw [image_univ, siloBotMeasure, Measure.restrict_univ] at h
  exact h

private def planeMeasure : Measure Vec2 :=
  ENNReal.ofReal (Real.pi / 4) •
    (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))).map WithLp.ofLp

private def liftPlane (f : Vec2 → Vec3) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (f p.ofLp)

private theorem plane_embedding {f : Vec2 → Vec3} (hf : Isometry (liftPlane f)) :
    MeasurableEmbedding f := by
  exact (MeasurableEquiv.toLp 2 Vec3).symm.measurableEmbedding.comp
    (hf.isClosedEmbedding.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 Vec2).measurableEmbedding)

/-- Transport diameter-based Hausdorff measure using the Euclidean metrics
before returning to the product coordinates. -/
private theorem area_range {f : Vec2 → Vec3} (hf : Isometry (liftPlane f)) :
    euclideanArea.restrict (range f) = planeMeasure.map f := by
  have h₂ : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Vec2) :=
    (MeasurableEquiv.toLp 2 Vec2).symm.measurable
  have h₃ : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Vec3) :=
    (MeasurableEquiv.toLp 2 Vec3).symm.measurableEmbedding
  have hr : (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Vec3) ⁻¹' range f =
      range (liftPlane f) := by
    ext x
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨WithLp.toLp 2 p, congrArg (WithLp.toLp 2) hp⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p.ofLp,rfl⟩
  have hm := (plane_embedding hf).measurable
  rw [euclideanArea, Measure.restrict_smul, h₃.restrict_map, hr,
    ← hf.map_hausdorffMeasure (Or.inl (by norm_num : (0 : ℝ) ≤ 2)),
    Measure.map_map h₃.measurable hf.continuous.measurable, planeMeasure,
    Measure.map_smul _ hm.aemeasurable, Measure.map_map hm h₂]
  rfl

private theorem horizontal_iso (z : ℝ) : Isometry (liftPlane fun p => mkVec3 p z) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two, liftPlane, mkVec3]

private theorem planeMeasure_scalar :
    ∃ c : ENNReal, planeMeasure = c • (volume : Measure Vec2) := by
  let μ := (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2)))
  let : μ.IsAddHaarMeasure := by
    simpa [μ] using (isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin 2)))
  let ν : Measure Vec2 := μ.map WithLp.ofLp
  let : ν.IsAddHaarMeasure := (EuclideanSpace.equiv (Fin 2) ℝ).isAddHaarMeasure_map μ
  have he : ν = (Measure.addHaarScalarFactor ν volume : ENNReal) • volume :=
    Measure.isAddLeftInvariant_eq_smul ν volume
  refine ⟨ENNReal.ofReal (Real.pi / 4) * Measure.addHaarScalarFactor ν volume, ?_⟩
  change ENNReal.ofReal (Real.pi / 4) • ν = _
  conv_lhs => rw [he, smul_smul]

/-- By uniqueness of Haar measure it suffices to calibrate a single unit
square. This scalar normalization is independent of the column mechanics. -/
theorem horizontalArea_iff_unit : HorizontalArea ↔
    euclideanArea ((fun p => mkVec3 p 0) '' square) = 1 := by
  have hm := plane_embedding (horizontal_iso 0)
  have he : euclideanArea ((fun p => mkVec3 p 0) '' square) = planeMeasure square := by
    rw [← Set.inter_eq_self_of_subset_left (image_subset_range (fun p => mkVec3 p 0) square),
      ← Measure.restrict_apply' hm.measurableSet_range, area_range (horizontal_iso 0),
      hm.map_apply, preimage_image_eq _ hm.injective]
  rw [he, HorizontalArea, area_range (horizontal_iso 0), hm.map_injective.eq_iff]
  constructor
  · intro h
    rw [h, area]
  · obtain ⟨c,hc⟩ := planeMeasure_scalar
    rw [hc, smul_apply, area, smul_eq_mul, mul_one]
    intro h
    rw [h, one_smul]

private theorem plane_area (ha : HorizontalArea) {f : Vec2 → Vec3}
    (hf : Isometry (liftPlane f)) (S : Set Vec2) :
    euclideanArea.restrict (f '' S) = (volume.restrict S).map f := by
  have he : planeMeasure = volume :=
    (plane_embedding (horizontal_iso 0)).map_injective
      ((area_range (horizontal_iso 0)).symm.trans ha)
  have hm := plane_embedding hf
  rw [← Measure.restrict_restrict_of_subset (image_subset_range f S), area_range hf, he,
    hm.restrict_map, preimage_image_eq _ hm.injective]

/-! ## Six disjoint faces -/

private def rect (A B : Set ℝ) : Set Vec2 := {p | p 0 ∈ A ∧ p 1 ∈ B}

private theorem rect_measure (A B : Set ℝ) :
    (volume.restrict (rect A B)).map MeasurableEquiv.finTwoArrow =
      (volume.restrict A).prod (volume.restrict B) := by
  rw [Measure.prod_restrict]
  exact ((volume_preserving_finTwoArrow ℝ).restrict_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (A ×ˢ B)).map_eq

private theorem square_rect :
    square = rect (Ioo (-1/2) (1/2)) (Ioo (-1/2) (1/2)) := by
  ext p
  simp only [square, Set.mem_pi, mem_univ, true_imp_iff, Fin.forall_fin_two, rect, mem_ofPred_eq]

private theorem square_closure :
    closure square = rect (Icc (-1/2) (1/2)) (Icc (-1/2) (1/2)) := by
  ext p
  simp only [square, closure_pi_set, closure_Ioo (by norm_num : (-1/2 : ℝ) ≠ 1/2),
    Set.mem_pi, mem_univ, true_imp_iff, Fin.forall_fin_two, rect, mem_ofPred_eq]

private theorem cap_area (ha : HorizontalArea) (z : ℝ) :
    euclideanArea.restrict (graphParam (fun _ => z) '' closure square) =
      siloBotMeasure square z := by
  have he : (volume : Measure Vec2).restrict (closure square) = volume.restrict square := by
    apply MeasurableEquiv.finTwoArrow.measurableEmbedding.map_injective
    rw [square_closure, square_rect, rect_measure, rect_measure,
      restrict_Ioo_eq_restrict_Icc]
  change euclideanArea.restrict ((fun p => mkVec3 p z) '' closure square) = _
  rw [plane_area ha (horizontal_iso z), he]
  rfl

private def vertical (f : ℝ → Vec2) (p : Vec2) : Vec3 := mkVec3 (f (p 0)) (p 1)

private theorem vertical_area (ha : HorizontalArea) {f : ℝ → Vec2}
    (hf : Measurable f) (hi : Isometry (liftPlane (vertical f)))
    {A : Set ℝ} (hA : volume.restrict A = sideLength) :
    euclideanArea.restrict (vertical f '' rect A (Ioo 0 1)) =
      siloWallMeasure (sideLength.map f) 1 := by
  have hprod : (sideLength.map f).prod sideLength =
      (sideLength.prod sideLength).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map sideLength sideLength hf measurable_id
  have he := rect_measure A (Ioo 0 1)
  rw [hA] at he
  change _ = ((sideLength.map f).prod sideLength).map (fun pz => mkVec3 pz.1 pz.2)
  rw [plane_area ha hi, hprod,
    Measure.map_map measurable_mkVec3_prod (hf.prodMap measurable_id), ← he,
    Measure.map_map (measurable_mkVec3_prod.comp (hf.prodMap measurable_id))
      MeasurableEquiv.finTwoArrow.measurable]
  rfl

/-- The first pair of walls includes the vertical edges. -/
private def xWall (c : ℝ) : Set Vec3 :=
  {x | x 0 = c ∧ x 1 ∈ Icc (-1/2 : ℝ) (1/2) ∧ x 2 ∈ Ioo 0 1}

/-- The second pair omits the vertical edges. -/
private def yWall (c : ℝ) : Set Vec3 :=
  {x | x 1 = c ∧ x 0 ∈ Ioo (-1/2 : ℝ) (1/2) ∧ x 2 ∈ Ioo 0 1}

private theorem xWall_area (ha : HorizontalArea) (s : ℝ) :
    euclideanArea.restrict (xWall (-1/2 + s)) =
      siloWallMeasure (sideLength.map (sideX s)) 1 := by
  have hi : Isometry (liftPlane (vertical (sideX s))) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two, liftPlane, vertical,
      mkVec3, sideX, offset₂]
  have he : xWall (-1/2 + s) = vertical (sideX s) '' rect (Icc 0 1) (Ioo 0 1) := by
    ext x
    constructor
    · rintro ⟨hx,hy,hz⟩
      refine ⟨![x 1 + 1/2, x 2], ⟨?_,hz⟩, ?_⟩
      · change x 1 + 1/2 ∈ Icc (0 : ℝ) 1
        constructor <;> linarith [hy.1,hy.2]
      · ext i
        fin_cases i <;> simp [vertical, mkVec3, sideX, offset₂, hx]
        ring
    · rintro ⟨p,⟨hy,hz⟩,rfl⟩
      refine ⟨rfl,?_,hz⟩
      change -1/2 + p 0 ∈ Icc (-1/2 : ℝ) (1/2)
      constructor <;> linarith [hy.1,hy.2]
  rw [he]
  exact vertical_area ha (by unfold sideX; fun_prop) hi restrict_Ioo_eq_restrict_Icc.symm

private theorem yWall_area (ha : HorizontalArea) (s : ℝ) :
    euclideanArea.restrict (yWall (-1/2 + s)) =
      siloWallMeasure (sideLength.map (sideY s)) 1 := by
  have hi : Isometry (liftPlane (vertical (sideY s))) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two, liftPlane, vertical,
      mkVec3, sideY, offset₂]
  have he : yWall (-1/2 + s) = vertical (sideY s) '' rect (Ioo 0 1) (Ioo 0 1) := by
    ext x
    constructor
    · rintro ⟨hy,hx,hz⟩
      refine ⟨![x 0 + 1/2, x 2], ⟨?_,hz⟩, ?_⟩
      · change x 0 + 1/2 ∈ Ioo (0 : ℝ) 1
        constructor <;> linarith [hx.1,hx.2]
      · ext i
        fin_cases i <;> simp [vertical, mkVec3, sideY, offset₂, hy]
        ring
    · rintro ⟨p,⟨hx,hz⟩,rfl⟩
      refine ⟨rfl,?_,hz⟩
      change -1/2 + p 0 ∈ Ioo (-1/2 : ℝ) (1/2)
      constructor <;> linarith [hx.1,hx.2]
  rw [he]
  exact vertical_area ha (by unfold sideY; fun_prop) hi rfl

private theorem wall_eq :
    siloWall square 1 = (xWall (1/2) ∪ xWall (-1/2)) ∪ (yWall (1/2) ∪ yWall (-1/2)) := by
  unfold siloWall
  rw [square_open.frontier_eq, square_closure, square_rect]
  ext x
  simp only [rect, horiz, xWall, yWall, mem_ofPred_eq, mem_union, Set.mem_sdiff, mem_Ioo,
    mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
  grind

/-- Product area on the four walls follows from the single horizontal
normalization. The vertical edges are null by the interval measure identity. -/
theorem wall_area (ha : HorizontalArea) :
    euclideanArea.restrict (siloWall square 1) = siloWallMeasure perimeter 1 := by
  have mx (c : ℝ) : MeasurableSet (xWall c) :=
    (isClosed_eq (continuous_apply 0) continuous_const).measurableSet.inter
      ((measurableSet_Icc.preimage (measurable_pi_apply 1)).inter
        (measurableSet_Ioo.preimage (measurable_pi_apply 2)))
  have my (c : ℝ) : MeasurableSet (yWall c) :=
    (isClosed_eq (continuous_apply 1) continuous_const).measurableSet.inter
      ((measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Ioo.preimage (measurable_pi_apply 2)))
  have dx : Disjoint (xWall (1/2)) (xWall (-1/2)) :=
    Set.disjoint_left.mpr fun _ h k => (by norm_num : (1/2 : ℝ) ≠ -1/2) (h.1.symm.trans k.1)
  have dy : Disjoint (yWall (1/2)) (yWall (-1/2)) :=
    Set.disjoint_left.mpr fun _ h k => (by norm_num : (1/2 : ℝ) ≠ -1/2) (h.1.symm.trans k.1)
  have dxy : Disjoint (xWall (1/2) ∪ xWall (-1/2)) (yWall (1/2) ∪ yWall (-1/2)) := by
    rw [Set.disjoint_left]
    rintro x (h | h) (k | k) <;> have hi := k.2.1 <;> rw [h.1] at hi <;> norm_num at hi
  have add (m n : Measure Vec2) [SFinite m] [SFinite n] :
      siloWallMeasure (m + n) 1 = siloWallMeasure m 1 + siloWallMeasure n 1 := by
    rw [siloWallMeasure, Measure.add_prod, Measure.map_add _ _ measurable_mkVec3_prod]
    rfl
  have xp := xWall_area ha 1
  have yp := yWall_area ha 1
  rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num] at xp yp
  have xm := xWall_area ha 0
  have ym := yWall_area ha 0
  rw [add_zero] at xm ym
  rw [wall_eq, Measure.restrict_union dxy ((my _).union (my _)),
    Measure.restrict_union dx (mx _), Measure.restrict_union dy (my _), xp, xm, yp, ym,
    perimeter, add, add, add, ← add_assoc]

/-- Area of the full boundary of the centered square column. The closed
horizontal faces include the rims, while the wall depths are strictly interior. -/
theorem surface_area (ha : HorizontalArea) :
    boundaryArea (siloDomain square 1) = siloBoundaryMeasure square perimeter 1 := by
  have hm (z : ℝ) : MeasurableSet (graphParam (fun _ => z) '' closure square) :=
    (measurableEmbedding_graphParam measurable_const).measurableSet_image.mpr
      isClosed_closure.measurableSet
  have hd : Disjoint (graphParam (fun _ => 0) '' closure square)
      (graphParam (fun _ => 1) '' closure square) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, _, rfl⟩ ⟨q, _, he⟩
    exact one_ne_zero (congrFun he 2)
  have hw : Disjoint (graphParam (fun _ => 0) '' closure square ∪
      graphParam (fun _ => 1) '' closure square) (siloWall square 1) := by
    rw [Set.disjoint_left]
    rintro _ (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) hx
    · exact lt_irrefl 0 hx.1.1
    · exact lt_irrefl 1 hx.1.2
  rw [boundaryArea, frontier_siloDomain square_open zero_lt_one,
    Measure.restrict_union hw (measurableSet_siloWall _ _),
    Measure.restrict_union hd (hm _), cap_area ha, cap_area ha, wall_area ha]
  rfl

/-! ## A family in which the wall cap matters -/

theorem domain_volume : volume.real (siloDomain square 1) = 1 := by
  simpa [expQuotPos, Measure.real, area] using
    integral_siloDomain_exp (H := 1) zero_le_one measurable_square (by simp [area]) 0

/-- The raw coefficient two violates the corner test, while the effective
coefficient one third passes. For any positive density and gravity the
lower bound is positive even with zero surcharge. The only geometric input
is the normalization of the area of the horizontal unit square. -/
theorem physical_family
    (hu : euclideanArea ((fun p => mkVec3 p 0) '' square) = 1)
    {P ρ g : ℝ} (hP : 0 ≤ P) (hρ : 0 < ρ) (hg : 0 < g) :
    let φ := Real.arctan (1/3)
    let α := 2 * radius * K_plus φ (1/2)
    let lower := P * Real.exp (-α) + ρ * g * expQuot α 1
    let upper := P * Real.exp α + ρ * g * expQuotPos α 1
    let Ω := siloDomain square 1
    let σ := stress P (ρ * g)
    let t := traction P (ρ * g)
    let F := bottomForce square 1 t
    volume.real Ω = 1 ∧ boundaryArea Ω = siloBoundaryMeasure square perimeter 1 ∧
    HDivTraction Ω σ (fun _ => (ρ * g) • eZ) t ∧ YieldField Ω σ φ 0 ∧
    (∀ x ∈ Ω, σ x ≠ 0) ∧ PlanarDefiningFunctions square perimeter normal ∧
    (∀ᵐ pz ∂wallArea perimeter 1, wallShear normal t pz ≤ 2 * wallPressure normal t pz) ∧
    (¬ (∀ᵐ p ∂perimeter,
      2 * |dotProduct p (horizTangent (normal p))| < dotProduct p (normal p))) ∧
    min 2 (Real.tan φ) = 1/3 ∧
    (∀ᵐ p ∂perimeter,
      let r := dotProduct p (normal p)
      let q := dotProduct p (horizTangent (normal p))
      1/3 * |q| < r ∧ (1/3) / Real.sqrt (r ^ 2 - (1/3) ^ 2 * q ^ 2) ≤ radius) ∧
    topSurcharge square t = P ∧ topMoment square t = 0 ∧ bottomMoment square 1 t = 0 ∧
    F = P + ρ * g ∧ 0 < F ∧ 0 < α ∧ 0 < lower ∧ lower ≤ F ∧ F ≤ upper ∧
    ∀ μb : ℝ, 0 ≤ μb →
      let eff := min μb (Real.tan φ)
      (1 / (1 + 1/2 * eff)) * lower ≤ F ∧ F ≤ (1 / (1 - 1/2 * eff)) * upper := by
  intro φ α lower upper Ω σ t F
  have hs := surface_area (horizontalArea_iff_unit.mpr hu)
  have hφ : 0 < φ ∧ φ < Real.pi / 2 :=
    ⟨Real.arctan_pos.mpr (by norm_num), Real.arctan_lt_pi_div_two _⟩
  have ht : Real.tan φ = 1/3 := Real.tan_arctan _
  have hm : min 2 (Real.tan φ) = 1/3 := by rw [ht]; norm_num
  have hw := mul_pos hρ hg
  obtain ⟨hF,hpos,hα,hl,hh,hr⟩ :=
    physical_two_sided hs hP hρ hg hφ (by rw [ht]; norm_num) (by norm_num) hm.le
  obtain ⟨hQ,_,hM,hB⟩ := loads P (ρ * g)
  have hq : 0 < expQuot α 1 := by
    rw [expQuot, ite_eq_right hα.ne', mul_one]
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))) hα
  exact ⟨domain_volume, hs, hdiv hs P (ρ * g), yield_field hφ hP hw,
    fun _ hx => (admissible hφ hP hw hx).2, planar, wall_friction hP hw (by norm_num),
    raw_corner_fails, hm, corner (by norm_num) le_rfl, hQ, hM, hB, hF, hpos, hα,
    add_pos_of_nonneg_of_pos (mul_nonneg hP (Real.exp_pos _).le) (mul_pos hw hq), hl, hh, hr⟩

/-- With the graph area formula as geometric input, the unit surcharge,
density and gravity example has floor load two and a strictly positive
continuum lower bound. -/
theorem physical_concrete (ha : SatisfiesGraphAreaFormula euclideanArea) :
    let φ := Real.arctan (1/3)
    let α := 2 * radius * K_plus φ (1/2)
    let Ω := siloDomain square 1
    let t := traction 1 1
    let F := bottomForce square 1 t
    boundaryArea Ω = siloBoundaryMeasure square perimeter 1 ∧
    HDivTraction Ω (stress 1 1) (fun _ => eZ) t ∧ YieldField Ω (stress 1 1) φ 0 ∧
    PlanarDefiningFunctions square perimeter normal ∧
    min 2 (Real.tan φ) = 1/3 ∧ topSurcharge square t = 1 ∧ F = 2 ∧
    0 < Real.exp (-α) + expQuot α 1 ∧
    Real.exp (-α) + expQuot α 1 ≤ F ∧ F ≤ Real.exp α + expQuotPos α 1 := by
  have h := physical_family (P := 1) (ρ := 1) (g := 1)
    (horizontalArea_iff_unit.mp (horizontalArea_of_graph ha)) zero_le_one zero_lt_one zero_lt_one
  simp only [one_mul, one_smul] at h
  obtain ⟨_,hs,hd,hy,_,hp,_,_,hm,_,hQ,_,_,hF,_,_,hl,h₁,h₂,_⟩ := h
  exact ⟨hs,hd,hy,hp,hm,hQ,hF.trans (by norm_num),hl,h₁,h₂⟩

end GranularArching.ColumnExample
