-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloFloor
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Distance gradients and the sloping graph in Theorems 1B and 5A

The coordinates of the differential are taken on ordinary real coordinate vectors.
All lengths and areas below are Euclidean, even though the function space used to
store the coordinates carries a sup norm.

`SatisfiesGraphAreaFormula.eikonal` uses the Lipschitz graph area formula on
the actual frontier. Given this area input, `hasEikonalRoofRepresentation_of_graph`
uses Gauss–Green and the shear trace inequality on the open vertical strip.
The Rademacher theorem in Mathlib supplies differentiability. We prove the unit
gradient, the surface density and the outward normal computation. The two floor
bounds use finite area and integrability of the vertical trace.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Euclidean gradient in the two horizontal coordinates. -/
def horizontalGradient (f : Vec2 → ℝ) (p : Vec2) : Vec2 :=
  fun i => fderiv ℝ f p (Pi.single i 1)

/-- The change from coordinate to Euclidean norm preserves Lipschitz continuity. -/
lemma lipschitz_distBoundary (D : Set Vec2) : ∃ K, LipschitzWith K (distBoundary D) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  exact ⟨_, (Metric.lipschitz_infDist_pt (e '' frontier D)).comp
    e.toContinuousLinearMap.lipschitzWith⟩

/-- Rademacher applied after changing coordinates to the Euclidean plane. -/
theorem ae_differentiableAt_distBoundary (D : Set Vec2) :
    ∀ᵐ p ∂volume, DifferentiableAt ℝ (distBoundary D) p := by
  obtain ⟨_, hl⟩ := lipschitz_distBoundary D
  exact hl.ae_differentiableAt

private lemma euclidean_dist_sq (p q : Vec2) :
    dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) ^ 2 =
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- At a differentiability point, every nearest boundary point gives the same
radial formula for the derivative. The squared distance to that point touches
the squared boundary distance from above. -/
lemma distBoundary_mul_horizontalGradient {D : Set Vec2} {p q : Vec2}
    (hd : DifferentiableAt ℝ (distBoundary D) p) (hq : q ∈ frontier D)
    (heq : distBoundary D p =
      dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q))
    (i : Fin 2) :
    distBoundary D p * horizontalGradient (distBoundary D) p i = p i - q i := by
  have hmin : IsLocalMin (fun x : Vec2 =>
      ((x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2) - distBoundary D x ^ 2) p := by
    apply Eventually.of_forall
    intro x
    simp only [← euclidean_dist_sq, heq, sub_self, sub_nonneg]
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hq)) 2
  have hcoord := fun j : Fin 2 =>
    ((hasFDerivAt_apply (𝕜 := ℝ) j p).sub_const (q j)).pow 2
  have hz := hmin.hasFDerivAt_eq_zero
    (((hcoord 0).add (hcoord 1)).sub (hd.hasFDerivAt.pow 2))
  have hi := DFunLike.congr_fun hz (Pi.single i 1)
  unfold horizontalGradient
  fin_cases i <;> simp [two_smul] at hi ⊢ <;> linarith

/-- An interior point has positive distance to a nearest boundary point. -/
lemma exists_nearest_frontier {D : Set Vec2} (hD : IsOpen D)
    (hproper : D ≠ univ) {p : Vec2} (hp : p ∈ D) :
    0 < distBoundary D p ∧ ∃ q ∈ frontier D, distBoundary D p =
      dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph
  have hne : (frontier D).Nonempty := nonempty_frontier_iff.mpr ⟨⟨p, hp⟩, hproper⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, heq⟩ :=
    (e.isClosedMap _ isClosed_frontier).exists_infDist_eq_dist (hne.image e) (e p)
  change distBoundary D p = dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 q) at heq
  have hpq : p ≠ q := by
    rw [hD.frontier_eq] at hq
    exact fun h => hq.2 (h ▸ hp)
  exact ⟨heq.symm ▸ dist_pos.mpr (e.injective.ne hpq), q, hq, heq⟩

/-- Unit Euclidean gradient at every interior differentiability point of
distance to the boundary of a proper open set. -/
theorem horizontalGradient_distBoundary_unit {D : Set Vec2} (hD : IsOpen D)
    (hproper : D ≠ univ) {p : Vec2} (hp : p ∈ D)
    (hd : DifferentiableAt ℝ (distBoundary D) p) :
    vec2NormSq (horizontalGradient (distBoundary D) p) = 1 := by
  obtain ⟨hn, q, hq, heq⟩ := exists_nearest_frontier hD hproper hp
  have hgrad := distBoundary_mul_horizontalGradient hd hq heq
  apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two, ← sq, mul_add, ← mul_pow,
    hgrad, mul_one]
  rw [heq, euclidean_dist_sq]

/-- The eikonal equation holds almost everywhere on the entire cross-section. -/
theorem ae_horizontalGradient_distBoundary_unit {D : Set Vec2} (hD : IsOpen D)
    (hproper : D ≠ univ) :
    ∀ᵐ p ∂volume.restrict D, vec2NormSq (horizontalGradient (distBoundary D) p) = 1 := by
  filter_upwards [ae_restrict_mem hD.measurableSet,
    ae_restrict_of_ae (ae_differentiableAt_distBoundary D)] with p hp hd
  exact horizontalGradient_distBoundary_unit hD hproper hp hd

/-! ## Differential geometry of a graph bounding an epigraph -/

/-- Parametrization of a graph, with vertical coordinate last. -/
def graphParam (f : Vec2 → ℝ) (p : Vec2) : Vec3 := mkVec3 p (f p)

private lemma horiz_mkVec3_eq (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

/-- Euclidean area Jacobian of a general two-parameter surface. -/
def surfaceJacobian (F : Vec2 → Vec3) (p : Vec2) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 =>
    dotProduct (fderiv ℝ F p (Pi.single i 1)) (fderiv ℝ F p (Pi.single j 1))))

/-- Euclidean surface density over horizontal Lebesgue measure. -/
def graphJacobian (f : Vec2 → ℝ) (p : Vec2) : ℝ :=
  Real.sqrt (1 + vec2NormSq (horizontalGradient f p))

/-- The sign of the last component selects the outward side for `f(p) < z`. -/
def graphNormal (f : Vec2 → ℝ) (p : Vec2) : Vec3 :=
  (graphJacobian f p)⁻¹ • mkVec3 (horizontalGradient f p) (-1)

lemma dotProduct_horizontalGradient (f : Vec2 → ℝ) (p v : Vec2) :
    dotProduct (horizontalGradient f p) v = fderiv ℝ f p v := by
  have hv : v 0 • (Pi.single 0 (1 : ℝ) : Vec2) + v 1 • (Pi.single 1 (1 : ℝ) : Vec2) = v := by
    ext i
    fin_cases i <;> simp
  calc
    _ = fderiv ℝ f p (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1) := by
        simp only [map_add, map_smul, smul_eq_mul, dotProduct, Fin.sum_univ_two,
          horizontalGradient]
        ring
    _ = _ := by rw [hv]

lemma fderiv_graphParam {f : Vec2 → ℝ} {p : Vec2} (hd : DifferentiableAt ℝ f p)
    (v : Vec2) :
    fderiv ℝ (graphParam f) p v = mkVec3 v (fderiv ℝ f p v) := by
  have h : DifferentiableAt ℝ (graphParam f) p := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).differentiableAt
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).differentiableAt
    · exact hd
  ext i
  change ((ContinuousLinearMap.proj i).comp (fderiv ℝ (graphParam f) p)) v = _
  rw [← fderiv_apply h]
  fin_cases i
  · change fderiv ℝ (fun x : Vec2 => x 0) p v = v 0
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).fderiv]
    rfl
  · change fderiv ℝ (fun x : Vec2 => x 1) p v = v 1
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).fderiv]
    rfl
  · rfl

/-- The graph area factor is the square root of the Gram determinant of
the two actual tangent vectors. -/
lemma graphJacobian_eq_sqrt_gram {f : Vec2 → ℝ} {p : Vec2}
    (hd : DifferentiableAt ℝ f p) :
    graphJacobian f p = surfaceJacobian (graphParam f) p := by
  unfold graphJacobian surfaceJacobian
  congr 1
  rw [Matrix.det_fin_two]
  simp [fderiv_graphParam hd, mkVec3, dotProduct, vec2NormSq, horizontalGradient,
    Fin.sum_univ_two, Fin.sum_univ_three]
  ring

private lemma graphJacobian_sq (f : Vec2 → ℝ) (p : Vec2) :
    graphJacobian f p ^ 2 = 1 + vec2NormSq (horizontalGradient f p) := by
  apply Real.sq_sqrt
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two, ← sq]
  positivity

lemma graphJacobian_pos (f : Vec2 → ℝ) (p : Vec2) : 0 < graphJacobian f p := by
  apply Real.sqrt_pos.mpr
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two, ← sq]
  positivity

private lemma graphNormal_aux (f : Vec2 → ℝ) (p : Vec2) (a : ℝ) :
    vec3NormSq (a • mkVec3 (horizontalGradient f p) (-1)) =
      (a * graphJacobian f p) ^ 2 := by
  rw [mul_pow, graphJacobian_sq]
  simp [vec3NormSq, vec2NormSq, dotProduct, mkVec3, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- The graph normal is the unique unit vector with negative last component
orthogonal to the range of the graph differential. -/
theorem eq_graphNormal_iff {f : Vec2 → ℝ} {p : Vec2} (hd : DifferentiableAt ℝ f p)
    (n : Vec3) :
    n = graphNormal f p ↔ vec3NormSq n = 1 ∧ n 2 < 0 ∧
      ∀ v : Vec2, dotProduct n (fderiv ℝ (graphParam f) p v) = 0 := by
  have hj := graphJacobian_pos f p
  constructor
  · rintro rfl
    refine ⟨?_, ?_, fun v => ?_⟩
    · rw [graphNormal, graphNormal_aux, inv_mul_cancel₀ hj.ne', one_pow]
    · change (graphJacobian f p)⁻¹ * (-1) < 0
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hj) neg_one_lt_zero
    · rw [graphNormal, smul_dotProduct, fderiv_graphParam hd, ← dotProduct_horizontalGradient]
      simp [dotProduct, mkVec3, Fin.sum_univ_two, Fin.sum_univ_three]
  · rintro ⟨hu, hn, ho⟩
    have hscaled : n = (-n 2) • mkVec3 (horizontalGradient f p) (-1) := by
      have h0 := ho (Pi.single 0 1)
      have h1 := ho (Pi.single 1 1)
      simp [fderiv_graphParam hd, mkVec3, dotProduct, Fin.sum_univ_three] at h0 h1
      ext i
      fin_cases i <;> simp [mkVec3, horizontalGradient] <;> linarith
    rw [hscaled, graphNormal_aux] at hu
    have he : -n 2 * graphJacobian f p = 1 := by
      apply (sq_eq_sq₀ (mul_pos (neg_pos.mpr hn) hj).le zero_le_one).mp
      rwa [one_pow]
    have hc : -n 2 = (graphJacobian f p)⁻¹ := eq_inv_of_mul_eq_one_left he
    exact hscaled.trans (by rw [hc, graphNormal])

/-! ## The clipped graph and its two branches -/

/-- Vertical coordinate of the entire graph, including the flat cap. -/
def eikonalElevation (D : Set Vec2) (H φ : ℝ) (p : Vec2) : ℝ :=
  H - eikonalHeight D H φ p

lemma continuous_distBoundary (D : Set Vec2) : Continuous (distBoundary D) := by
  obtain ⟨_, hl⟩ := lipschitz_distBoundary D
  exact hl.continuous

lemma lipschitz_eikonalElevation (D : Set Vec2) (H φ : ℝ) :
    ∃ K, LipschitzWith K (eikonalElevation D H φ) := by
  obtain ⟨_, hl⟩ := lipschitz_distBoundary D
  let L := (Real.tan φ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have he : eikonalElevation D H φ =
      fun p => H - min H (L (distBoundary D p)) := by
    ext p
    simp [eikonalElevation, eikonalHeight, L, div_eq_mul_inv, mul_comm]
  rw [he]
  exact ⟨_, (LipschitzWith.const H).sub ((L.lipschitzWith.comp hl).const_min H)⟩

lemma measurableSet_eikonalRoofProj {D : Set Vec2} (hD : IsOpen D) (H φ : ℝ) :
    MeasurableSet (eikonalRoofProj D H φ) :=
  (hD.inter (isOpen_lt (continuous_distBoundary D) continuous_const)).measurableSet

lemma eikonalElevation_on_roof {D : Set Vec2} {H φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {p : Vec2} (hp : p ∈ eikonalRoofProj D H φ) :
    eikonalElevation D H φ p = H - distBoundary D p / Real.tan φ ∧
      0 < eikonalElevation D H φ p := by
  have hlt := (div_lt_iff₀ (tan_pos_of_mem_Ioo hφ)).mpr hp.2
  rw [eikonalElevation, eikonalHeight, min_eq_right hlt.le]
  exact ⟨rfl, sub_pos.mpr hlt⟩

lemma eikonalElevation_on_cap {D : Set Vec2} {H φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {p : Vec2} (hp : p ∈ eikonalCapProj D H φ) :
    eikonalElevation D H φ p = 0 ∧ graphJacobian (eikonalElevation D H φ) p = 1 := by
  have hle : H * Real.tan φ ≤ distBoundary D p := le_of_not_gt fun h => hp.2 ⟨hp.1, h⟩
  have he : eikonalElevation D H φ p = 0 := by
    rw [eikonalElevation, eikonalHeight,
      min_eq_left ((le_div_iff₀ (tan_pos_of_mem_Ioo hφ)).mpr hle), sub_self]
  have hmin : IsLocalMin (eikonalElevation D H φ) p := by
    apply Eventually.of_forall
    intro x
    rw [he]
    exact sub_nonneg.mpr (min_le_left _ _)
  exact ⟨he, by simp [graphJacobian, horizontalGradient, hmin.fderiv_eq_zero, vec2NormSq]⟩

/-- On the strict branch clipping is inactive in a neighborhood. -/
lemma hasFDerivAt_eikonalElevation {D : Set Vec2} {H φ : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) {p : Vec2} (hp : p ∈ eikonalRoofProj D H φ)
    (hd : DifferentiableAt ℝ (distBoundary D) p) :
    HasFDerivAt (eikonalElevation D H φ)
      (-((Real.tan φ)⁻¹ • fderiv ℝ (distBoundary D) p)) p := by
  apply ((hd.hasFDerivAt.mul_const (Real.tan φ)⁻¹).const_sub H).congr_of_eventuallyEq
  have hlt := (div_lt_iff₀ (tan_pos_of_mem_Ioo hφ)).mpr hp.2
  filter_upwards [(((continuous_distBoundary D).div_const (Real.tan φ)).continuousAt
    (gt_mem_nhds hlt))] with x hx
  change distBoundary D x / Real.tan φ < H at hx
  rw [eikonalElevation, eikonalHeight, min_eq_right hx.le, div_eq_mul_inv]

/-- Both the area factor and the normal are forced by the distance differential. -/
theorem eikonalElevation_geometry {D : Set Vec2} {H φ : ℝ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {p : Vec2} (hp : p ∈ eikonalRoofProj D H φ)
    (hd : DifferentiableAt ℝ (distBoundary D) p) :
    graphJacobian (eikonalElevation D H φ) p = 1 / Real.sin φ ∧
      graphNormal (eikonalElevation D H φ) p =
        eikonalRoofNormal φ (horizontalGradient (distBoundary D) p) := by
  have hu := horizontalGradient_distBoundary_unit hD hproper hp.1 hd
  have hs := sin_pos_of_mem_Ioo hφ
  have hg : horizontalGradient (eikonalElevation D H φ) p =
      (-(Real.tan φ)⁻¹) • horizontalGradient (distBoundary D) p := by
    ext i
    simp [horizontalGradient, (hasFDerivAt_eikonalElevation hφ hp hd).fderiv]
  have hj : graphJacobian (eikonalElevation D H φ) p = 1 / Real.sin φ := by
    apply (sq_eq_sq₀ (graphJacobian_pos _ _).le (div_pos one_pos hs).le).mp
    rw [graphJacobian_sq, hg, vec2NormSq, smul_dotProduct, dotProduct_smul,
      ← vec2NormSq, hu, smul_eq_mul, smul_eq_mul, Real.tan_eq_sin_div_cos, inv_div]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq φ]
  refine ⟨hj, ?_⟩
  rw [graphNormal, hj, hg, Real.tan_eq_sin_div_cos, inv_div]
  ext i
  fin_cases i <;> simp [mkVec3, eikonalRoofNormal] <;> field_simp

theorem ae_eikonalElevation_geometry {D : Set Vec2} {H φ : ℝ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φ),
      DifferentiableAt ℝ (eikonalElevation D H φ) p ∧
      vec2NormSq (horizontalGradient (distBoundary D) p) = 1 ∧
      graphJacobian (eikonalElevation D H φ) p = 1 / Real.sin φ ∧
      graphNormal (eikonalElevation D H φ) p =
        eikonalRoofNormal φ (horizontalGradient (distBoundary D) p) := by
  filter_upwards [ae_restrict_mem (measurableSet_eikonalRoofProj hD H φ),
    ae_restrict_of_ae (ae_differentiableAt_distBoundary D)] with p hp hd
  exact ⟨(hasFDerivAt_eikonalElevation hφ hp hd).differentiableAt,
    horizontalGradient_distBoundary_unit hD hproper hp.1 hd,
    eikonalElevation_geometry hD hproper hφ hp hd⟩

/-! ## The actual boundary of the open solid -/

lemma eikonalElevation_lt_height {D : Set Vec2} {H φ : ℝ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {p : Vec2} (hp : p ∈ D) : eikonalElevation D H φ p < H :=
  sub_lt_self _ (lt_min hH
    (div_pos (exists_nearest_frontier hD hproper hp).1 (tan_pos_of_mem_Ioo hφ)))

private lemma mkVec3_horiz_eq (x : Vec3) : mkVec3 (horiz x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

private lemma mkVec3_mem_eikonalSolid_iff {D : Set Vec2} {H φ z : ℝ} {p : Vec2} :
    mkVec3 p z ∈ eikonalSolid D H φ ↔ p ∈ D ∧ z ∈ Ioo (eikonalElevation D H φ p) H := by
  simp only [eikonalSolid, Set.mem_ofPred_eq, horiz_mkVec3_eq]
  rfl

private lemma vertical_segment_mem_closure {D : Set Vec2} {H φ : ℝ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {p : Vec2} (hp : p ∈ D) :
    Icc (eikonalElevation D H φ p) H ⊆ mkVec3 p ⁻¹' closure (eikonalSolid D H φ) := by
  have hc : Continuous (mkVec3 p) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  rw [← closure_Ioo (eikonalElevation_lt_height hD hproper hH hφ hp).ne]
  exact closure_minimal (fun _ hz => subset_closure
    (mkVec3_mem_eikonalSolid_iff.mpr ⟨hp, hz⟩)) (isClosed_closure.preimage hc)

/-- The entire rim belongs to the base over the closure. At a frontier
point of the planar domain the distance vanishes, so there is no side wall. -/
theorem frontier_eikonalSolid {D : Set Vec2} {H φ : ℝ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    frontier (eikonalSolid D H φ) =
      (graphParam (fun _ => H) '' closure D) ∪ (graphParam (eikonalElevation D H φ) '' D) := by
  have hh : Continuous horiz := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply (0 : Fin 3)
    · exact continuous_apply (1 : Fin 3)
  have hz : Continuous (fun x : Vec3 => x 2) := continuous_apply _
  obtain ⟨_, hl⟩ := lipschitz_eikonalElevation D H φ
  have he := hl.continuous.comp hh
  have hopen : IsOpen (eikonalSolid D H φ) :=
    (hD.preimage hh).inter ((isOpen_lt he hz).inter (isOpen_lt hz continuous_const))
  have hsub : closure (eikonalSolid D H φ) ⊆
      {x : Vec3 | horiz x ∈ closure D ∧ eikonalElevation D H φ (horiz x) ≤ x 2 ∧ x 2 ≤ H} :=
    closure_minimal (fun _ hx => ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩)
      ((isClosed_closure.preimage hh).inter
        ((isClosed_le he hz).inter (isClosed_le hz continuous_const)))
  rw [hopen.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hout⟩
    obtain ⟨hp, hlow, hhigh⟩ := hsub hx
    rcases hhigh.eq_or_lt with h | h
    · exact Or.inl ⟨horiz x, hp, by rw [graphParam, ← h, mkVec3_horiz_eq]⟩
    have hin : horiz x ∈ D := by
      by_contra hn
      have hfr : horiz x ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hp, hn⟩
      have hd : distBoundary D (horiz x) = 0 :=
        Metric.infDist_zero_of_mem (mem_image_of_mem _ hfr)
      rw [eikonalElevation, eikonalHeight, hd, zero_div, min_eq_right hH.le, sub_zero] at hlow
      exact h.not_ge hlow
    have heq := hlow.eq_of_not_lt (fun ht => hout ⟨hin, ht, h⟩)
    exact Or.inr ⟨horiz x, hin, by rw [graphParam, heq, mkVec3_horiz_eq]⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hc : Continuous (graphParam (fun _ => H)) := by
        apply continuous_pi
        intro i
        fin_cases i
        · exact continuous_apply (0 : Fin 2)
        · exact continuous_apply (1 : Fin 2)
        · exact continuous_const
      have hpre : D ⊆ graphParam (fun _ => H) ⁻¹' closure (eikonalSolid D H φ) :=
        fun _ hq => vertical_segment_mem_closure hD hproper hH hφ hq
          (right_mem_Icc.mpr (eikonalElevation_lt_height hD hproper hH hφ hq).le)
      exact ⟨closure_minimal hpre (isClosed_closure.preimage hc) hp,
        fun hx => lt_irrefl H hx.2.2⟩
    · refine ⟨vertical_segment_mem_closure hD hproper hH hφ hp
        (left_mem_Icc.mpr (eikonalElevation_lt_height hD hproper hH hφ hp).le), ?_⟩
      exact fun hx => lt_irrefl _ (mkVec3_mem_eikonalSolid_iff.mp hx).2.1

/-! ## Surface measure and the cap/roof decomposition -/

/-- The graph area formula, written as a pushforward. Its identification with
physical surface measure is the geometric textbook input in the results below. -/
def graphAreaMeasure (S : Set Vec2) (f : Vec2 → ℝ) : Measure Vec3 :=
  ((volume.restrict S).withDensity
    (fun p => ENNReal.ofReal (surfaceJacobian (graphParam f) p))).map (graphParam f)

lemma measurableEmbedding_graphParam {f : Vec2 → ℝ} (hf : Measurable f) :
    MeasurableEmbedding (graphParam f) := by
  have hleft : Function.LeftInverse horiz (graphParam f) := fun p => horiz_mkVec3_eq p _
  exact (measurable_mkVec3_prod.comp (measurable_id.prodMk hf)).measurableEmbedding
    hleft.injective

lemma graphAreaMeasure_of_ae_const {S : Set Vec2} {f : Vec2 → ℝ} {a : ℝ}
    (hd : ∀ᵐ p ∂volume.restrict S, DifferentiableAt ℝ f p)
    (ha : ∀ᵐ p ∂volume.restrict S, graphJacobian f p = a) :
    graphAreaMeasure S f = (ENNReal.ofReal a • volume.restrict S).map (graphParam f) := by
  have he : (fun p => ENNReal.ofReal (surfaceJacobian (graphParam f) p)) =ᵐ[volume.restrict S]
      (fun _ => ENNReal.ofReal a) := by
    filter_upwards [hd, ha] with p hp hj
    rw [← graphJacobian_eq_sqrt_gram hp, hj]
  rw [graphAreaMeasure, withDensity_congr_ae he, withDensity_const]

lemma graphAreaMeasure_cap {D : Set Vec2} {H φ : ℝ} (hD : IsOpen D)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    graphAreaMeasure (eikonalCapProj D H φ) (eikonalElevation D H φ) =
      siloTopMeasure (eikonalCapProj D H φ) := by
  have h : ∀ᵐ p ∂volume.restrict (eikonalCapProj D H φ), p ∈ eikonalCapProj D H φ :=
    ae_restrict_mem (hD.measurableSet.diff (measurableSet_eikonalRoofProj hD H φ))
  obtain ⟨_, hl⟩ := lipschitz_eikonalElevation D H φ
  rw [graphAreaMeasure_of_ae_const (a := 1)
    (ae_restrict_of_ae hl.ae_differentiableAt)
    (h.mono fun _ hp => (eikonalElevation_on_cap hφ hp).2), ENNReal.ofReal_one, one_smul]
  apply Measure.map_congr
  filter_upwards [h] with p hp
  exact congrArg (mkVec3 p) (eikonalElevation_on_cap hφ hp).1

lemma graphAreaMeasure_roof {D : Set Vec2} {H φ : ℝ} (hD : IsOpen D)
    (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    graphAreaMeasure (eikonalRoofProj D H φ) (eikonalElevation D H φ) =
      eikonalRoofMeasure D H φ := by
  have h := ae_eikonalElevation_geometry (H := H) hD hproper hφ
  rw [graphAreaMeasure_of_ae_const (h.mono fun _ hp => hp.1) (h.mono fun _ hp => hp.2.2.1)]
  apply Measure.map_congr
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (measurableSet_eikonalRoofProj hD H φ)] with p hp
  exact congrArg (mkVec3 p) (eikonalElevation_on_roof hφ hp).1

/-- The flat and sloping parts partition the graph area. The threshold is
included in the cap, so no assumption on the measure of a level set is needed. -/
theorem graphAreaMeasure_eikonalElevation {D : Set Vec2} {H φ : ℝ} (hD : IsOpen D)
    (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    graphAreaMeasure D (eikonalElevation D H φ) =
      siloTopMeasure (eikonalCapProj D H φ) + eikonalRoofMeasure D H φ := by
  have hsplit := Measure.restrict_inter_add_sdiff (μ := volume) D
    (measurableSet_eikonalRoofProj hD H φ)
  have hsub : eikonalRoofProj D H φ ⊆ D := fun _ hp => hp.1
  rw [inter_eq_self_of_subset_right hsub, add_comm] at hsplit
  obtain ⟨_, hl⟩ := lipschitz_eikonalElevation D H φ
  rw [← graphAreaMeasure_cap hD hφ, ← graphAreaMeasure_roof hD hproper hφ]
  unfold graphAreaMeasure
  rw [← hsplit, withDensity_add_measure, Measure.map_add _ _
    (measurableEmbedding_graphParam hl.continuous.measurable).measurable]
  rfl

/-- Textbook graph area formula for a supplied Euclidean surface measure
(Evans–Gariepy, §3.3). The density in `graphAreaMeasure` is the square root
of the Gram determinant of the parametrization's derivative. -/
def SatisfiesGraphAreaFormula (ν : Measure Vec3) : Prop :=
  ∀ (S : Set Vec2) (f : Vec2 → ℝ), MeasurableSet S → (∃ K, LipschitzWith K f) →
    ν.restrict (graphParam f '' S) = graphAreaMeasure S f

/-- Physical boundary area consists of the base and the single clipped graph.
This local form suffices if the boundary measure is given directly. -/
def HasEikonalGraphArea (D : Set Vec2) (H φ : ℝ) (μ : Measure Vec3) : Prop :=
  μ = siloBotMeasure D H + graphAreaMeasure D (eikonalElevation D H φ)

/-- Apply the general graph area formula twice. The base includes the rim,
whose area is zero by the planar null-frontier hypothesis. -/
theorem SatisfiesGraphAreaFormula.eikonal {ν : Measure Vec3}
    (hArea : SatisfiesGraphAreaFormula ν) {D : Set Vec2} {H φ : ℝ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    HasEikonalGraphArea D H φ (ν.restrict (frontier (eikonalSolid D H φ))) := by
  have hdisj : Disjoint (graphParam (fun _ => H) '' closure D)
      (graphParam (eikonalElevation D H φ) '' D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, _, rfl⟩ ⟨q, hq, he⟩
    exact (eikonalElevation_lt_height hD hproper hH hφ hq).ne (congrFun he 2)
  have hm : MeasurableSet (graphParam (fun _ => H) '' closure D) :=
    (measurableEmbedding_graphParam measurable_const).measurableSet_image.mpr
      isClosed_closure.measurableSet
  have hbase : graphAreaMeasure (closure D) (fun _ => H) = siloBotMeasure D H := by
    have hd : ∀ᵐ p ∂volume.restrict (closure D), DifferentiableAt ℝ (fun _ => H) p :=
      Eventually.of_forall fun _ => differentiableAt_const _
    have hj : ∀ᵐ p ∂volume.restrict (closure D), graphJacobian (fun _ => H) p = 1 := by
      apply Eventually.of_forall
      intro p
      simp [graphJacobian, horizontalGradient, vec2NormSq]
    rw [graphAreaMeasure_of_ae_const hd hj, ENNReal.ofReal_one, one_smul,
      Measure.restrict_congr_set (closure_ae_eq_of_null_frontier hfr)]
    rfl
  rw [HasEikonalGraphArea, frontier_eikonalSolid hD hproper hH hφ,
    Measure.restrict_union' hdisj hm,
    hArea _ _ isClosed_closure.measurableSet ⟨_, LipschitzWith.const H⟩,
    hArea _ _ hD.measurableSet (lipschitz_eikonalElevation D H φ), hbase]

theorem HasEikonalGraphArea.eq_eikonalBoundaryMeasure {D : Set Vec2} {H φ : ℝ}
    {μ : Measure Vec3} (hArea : HasEikonalGraphArea D H φ μ)
    (hD : IsOpen D) (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    μ = eikonalBoundaryMeasure D H φ := by
  unfold HasEikonalGraphArea at hArea
  rw [hArea, graphAreaMeasure_eikonalElevation hD hproper hφ, ← add_assoc]
  rfl

/-- Surface-a.e. assertions on the open vertical strip are equivalent to
horizontal Lebesgue-a.e. assertions on the sloping projection. -/
theorem HasEikonalGraphArea.ae_on_roof_iff {D : Set Vec2} {H φ : ℝ}
    {μ : Measure Vec3} (hArea : HasEikonalGraphArea D H φ μ)
    (hD : IsOpen D) (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {P : Vec3 → Prop} :
    (∀ᵐ x ∂μ, x 2 ∈ Ioo 0 H → P x) ↔
    ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φ),
      P (mkVec3 p (H - distBoundary D p / Real.tan φ)) := by
  have hflat (z : ℝ) : MeasurableEmbedding (fun p => mkVec3 p z) :=
    measurableEmbedding_graphParam (f := fun _ => z) measurable_const
  have hm : MeasurableEmbedding (fun p => mkVec3 p (H - distBoundary D p / Real.tan φ)) :=
    measurableEmbedding_graphParam (continuous_const.sub
      ((continuous_distBoundary D).div_const _)).measurable
  have hne : ENNReal.ofReal (1 / Real.sin φ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos one_pos (sin_pos_of_mem_Ioo hφ))).ne'
  rw [hArea.eq_eikonalBoundaryMeasure hD hproper hφ, eikonalBoundaryMeasure,
    ae_add_measure_iff, ae_add_measure_iff, siloBotMeasure, eikonalRoofMeasure,
    (hflat H).ae_map_iff, (hflat 0).ae_map_iff, hm.ae_map_iff,
    Measure.ae_ennreal_smul_measure_iff hne]
  constructor
  · rintro ⟨_, hpull⟩
    filter_upwards [hpull, ae_restrict_mem (measurableSet_eikonalRoofProj hD H φ)]
      with p h hp
    have hpos := (exists_nearest_frontier hD hproper hp.1).1
    have ht := tan_pos_of_mem_Ioo hφ
    exact h ⟨sub_pos.mpr ((div_lt_iff₀ ht).mpr hp.2), sub_lt_self _ (div_pos hpos ht)⟩
  · intro h
    exact ⟨⟨Eventually.of_forall fun _ hx => (lt_irrefl H hx.2).elim,
      Eventually.of_forall fun _ hx => (lt_irrefl (0 : ℝ) hx.1).elim⟩,
      h.mono fun _ hp _ => hp⟩

/-- Identification of the outward unit normal on the physical sloping
surface, directly in terms of the tangent space of the parametrization. -/
theorem HasEikonalGraphArea.ae_normal_iff {D : Set Vec2} {H φ : ℝ}
    {μ : Measure Vec3} (hArea : HasEikonalGraphArea D H φ μ)
    (hD : IsOpen D) (hproper : D ≠ univ) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    ∀ᵐ x ∂μ, x 2 ∈ Ioo 0 H → ∀ n : Vec3,
      n = graphNormal (eikonalElevation D H φ) (horiz x) ↔
        vec3NormSq n = 1 ∧ n 2 < 0 ∧ ∀ v : Vec2,
          dotProduct n (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0 := by
  rw [hArea.ae_on_roof_iff hD hproper hφ]
  filter_upwards [ae_eikonalElevation_geometry (H := H) hD hproper hφ] with p hp n
  rw [horiz_mkVec3_eq]
  exact eq_graphNormal_iff hp.1 n

/-! ## Gauss–Green and the Mohr–Coulomb trace on the physical graph -/

/-- The shear part of the Mohr–Coulomb trace condition on the portion of
the graph in `0 < z < H`. The trace is specified on surface measure and need
not be obtained by evaluating a representative of the bulk stress there. -/
def HasGraphShearTrace (f : Vec2 → ℝ) (H φ c : ℝ) (μ : Measure Vec3)
    (t_n : Vec3 → Vec3) : Prop :=
  ∀ᵐ x ∂μ, x 2 ∈ Ioo 0 H →
    let n := graphNormal f (horiz x)
    vec3Norm (t_n x - dotProduct n (t_n x) • n) ≤ dotProduct n (t_n x) * Real.tan φ + c

/-- A trace specified using an independent outward unit normal only requires
orthogonality to the graph differential and the sign of the vertical component
to identify its normal. -/
theorem HasGraphShearTrace.of_outward_normal {D : Set Vec2} {H φ c : ℝ}
    {μ : Measure Vec3} {n t_n : Vec3 → Vec3} (hD : IsOpen D) (hproper : D ≠ univ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hArea : HasEikonalGraphArea D H φ μ)
    (hNormal : ∀ᵐ x ∂μ, x 2 ∈ Ioo 0 H → vec3NormSq (n x) = 1 ∧ n x 2 < 0 ∧
      ∀ v : Vec2, dotProduct (n x)
        (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0)
    (hTrace : ∀ᵐ x ∂μ, x 2 ∈ Ioo 0 H →
      vec3Norm (t_n x - dotProduct (n x) (t_n x) • n x) ≤
        dotProduct (n x) (t_n x) * Real.tan φ + c) :
    HasGraphShearTrace (eikonalElevation D H φ) H φ c μ t_n := by
  unfold HasGraphShearTrace
  filter_upwards [hArea.ae_normal_iff hD hproper hφ, hNormal, hTrace] with x he hn ht hx
  dsimp only
  rw [← (he hx (n x)).mpr (hn hx)]
  exact ht hx

/-- The graph area formula (including the null rim), weak Gauss–Green and
the surface trace bound suffice for the original representation. The witness
is the gradient of boundary distance. The normal stress bound follows from
nonnegativity of shear magnitude. -/
theorem hasEikonalRoofRepresentation_of_graph
    {D : Set Vec2} {H φ c : ℝ} {σ : Vec3 → Mat3} {divσ t_n : Vec3 → Vec3}
    {μ : Measure Vec3} (hD : IsOpen D) (hproper : D ≠ univ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hArea : HasEikonalGraphArea D H φ μ)
    (hGG : SatisfiesGaussGreen (eikonalSolid D H φ) μ σ divσ t_n)
    (hTrace : HasGraphShearTrace (eikonalElevation D H φ) H φ c μ t_n) :
    HasEikonalRoofRepresentation D H φ c σ divσ t_n := by
  refine ⟨(hArea.eq_eikonalBoundaryMeasure hD hproper hφ) ▸ hGG,
    horizontalGradient (distBoundary D), ?_⟩
  rw [HasGraphShearTrace, hArea.ae_on_roof_iff hD hproper hφ] at hTrace
  filter_upwards [hTrace,
    ae_eikonalElevation_geometry (H := H) hD hproper hφ] with p ht hg
  dsimp only at ht
  rw [horiz_mkVec3_eq, hg.2.2.2] at ht
  refine ⟨hg.2.1, (div_le_iff₀ (tan_pos_of_mem_Ioo hφ)).mpr ?_, ht⟩
  exact neg_le_iff_add_nonneg.mpr ((vec3Norm_nonneg _).trans ht)

/-- Frontier version with the textbook area formula, Gauss–Green, geometric
normal data and the physical shear trace as separate inputs. No projected
trace law or prescribed distance gradient enters the hypotheses. -/
theorem hasEikonalRoofRepresentation_of_frontier
    {D : Set Vec2} {H φ c : ℝ} {σ : Vec3 → Mat3} {divσ t_n n : Vec3 → Vec3}
    {ν : Measure Vec3} (hD : IsOpen D) (hproper : D ≠ univ)
    (hfr : volume (frontier D) = 0) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hArea : SatisfiesGraphAreaFormula ν)
    (hGG : SatisfiesGaussGreen (eikonalSolid D H φ)
      (ν.restrict (frontier (eikonalSolid D H φ))) σ divσ t_n)
    (hNormal : ∀ᵐ x ∂ν.restrict (frontier (eikonalSolid D H φ)), x 2 ∈ Ioo 0 H →
      vec3NormSq (n x) = 1 ∧ n x 2 < 0 ∧ ∀ v : Vec2,
        dotProduct (n x) (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0)
    (hTrace : ∀ᵐ x ∂ν.restrict (frontier (eikonalSolid D H φ)), x 2 ∈ Ioo 0 H →
      vec3Norm (t_n x - dotProduct (n x) (t_n x) • n x) ≤
        dotProduct (n x) (t_n x) * Real.tan φ + c) :
    HasEikonalRoofRepresentation D H φ c σ divσ t_n := by
  have ha := hArea.eikonal hD hproper hfr hH hφ
  exact hasEikonalRoofRepresentation_of_graph hD hproper hφ ha hGG
    (HasGraphShearTrace.of_outward_normal hD hproper hφ ha hNormal hTrace)

private lemma proper_of_finite_area {D : Set Vec2} (hfin : volume D ≠ ⊤) : D ≠ univ := by
  intro h
  apply hfin
  rw [h, volume_pi, Measure.pi_univ, Fin.prod_univ_two]
  simp

/-- The solid is contained in a finite-volume slab over the cross-section. -/
lemma volume_eikonalSolid_ne_top {D : Set Vec2} (hfin : volume D ≠ ⊤) (H φ : ℝ) :
    volume (eikonalSolid D H φ) ≠ ⊤ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  have hsub : e.symm ⁻¹' eikonalSolid D H φ ⊆ Ioo (0 : ℝ) H ×ˢ D := by
    rintro ⟨z, p⟩ hp
    change mkVec3 p z ∈ eikonalSolid D H φ at hp
    obtain ⟨hpD, hl, hu⟩ := mkVec3_mem_eikonalSolid_iff.mp hp
    have hle : eikonalHeight D H φ p ≤ H := min_le_left _ _
    exact ⟨⟨lt_of_le_of_lt (sub_nonneg.mpr hle) hl, hu⟩, hpD⟩
  rw [← hmp.measure_preimage_emb e.symm.measurableEmbedding (eikonalSolid D H φ)]
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

/-- Theorem 1B with the graph area, Gauss–Green and trace inputs separated.
Only the vertical component of the boundary trace needs to be integrable. -/
theorem theorem_1B_eikonal_floor_of_graph
    {D : Set Vec2} {H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    {μ : Measure Vec3} (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hD : IsOpen D) (hfin : volume D ≠ ⊤)
    (hArea : HasEikonalGraphArea D H φ μ)
    (hGG : SatisfiesGaussGreen (eikonalSolid D H φ) μ σ (fun _ => (ρ * g) • eZ) t_n)
    (hTrace : HasGraphShearTrace (eikonalElevation D H φ) H φ c μ t_n)
    (hInt : Integrable (fun x => dotProduct eZ (t_n x)) μ) :
    bottomForce D H t_n ≥
      ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      (∫ p in eikonalCapProj D H φ, -(t_n (mkVec3 p 0) 2)) -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) := by
  have hp := proper_of_finite_area hfin
  exact theorem_1B_eikonal_floor hH hφ hD.measurableSet hfin
    (hasEikonalRoofRepresentation_of_graph hD hp hφ hArea hGG hTrace)
    (integrableOn_const (hs := volume_eikonalSolid_ne_top hfin H φ))
    ((hArea.eq_eikonalBoundaryMeasure hD hp hφ) ▸ hInt)

/-- Theorem 5A for a trapdoor, using only data on its own eikonal solid. -/
theorem theorem_5A_trapdoor_floor_of_graph
    {B : Set Vec2} {H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    {μ : Measure Vec3} (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hArea : HasEikonalGraphArea B H φ μ)
    (hGG : SatisfiesGaussGreen (eikonalSolid B H φ) μ σ (fun _ => (ρ * g) • eZ) t_n)
    (hTrace : HasGraphShearTrace (eikonalElevation B H φ) H φ c μ t_n)
    (hInt : Integrable (fun x => dotProduct eZ (t_n x)) μ) :
    bottomForce B H t_n ≥
      ρ * g * (∫ p in B, eikonalHeight B H φ p) +
      (∫ p in eikonalCapProj B H φ, -(t_n (mkVec3 p 0) 2)) -
      (c / Real.tan φ) * volume.real (eikonalRoofProj B H φ) :=
  theorem_1B_eikonal_floor_of_graph hH hφ hB hfin hArea hGG hTrace hInt

end GranularArching
