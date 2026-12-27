-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Cohesive
public import GranularArching.Theorems.GeometryIntegrals

/-!
# Sharp perimeter constants in Theorems 1A and 2A

The support and lever are computed from the same outward normal as in the wall
inequalities. Perimeter measure is arclength. On a square the vertices carry no
mass, so sharpness of a bound on an open face requires a limiting argument.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open MeasureTheory Set Filter

namespace GranularArching

/-- Support distance from the origin in the direction of the wall normal. -/
def wallSupport (n : Vec2 → Vec2) (p : Vec2) : ℝ := dotProduct p (n p)

/-- Signed tangential lever for the positive quarter turn of the normal. -/
def wallLever (n : Vec2 → Vec2) (p : Vec2) : ℝ := dotProduct p (horizTangent (n p))

/-- Theorem 1A requires a strictly positive essential infimum of this margin. -/
def wallMargin (n : Vec2 → Vec2) (μw : ℝ) (p : Vec2) : ℝ :=
  wallSupport n p - μw * |wallLever n p|

/-- The local ratio whose perimeter essential supremum is λ⁺. -/
def wallCornerRatio (n : Vec2 → Vec2) (μw : ℝ) (p : Vec2) : ℝ :=
  μw / Real.sqrt (wallSupport n p ^ 2 - μw ^ 2 * wallLever n p ^ 2)

private lemma continuous_normSq : Continuous vec2NormSq := by
  change Continuous (fun p : Vec2 => vec2NormSq p)
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two]
  fun_prop

/-! ## Centered circle -/

def circleWallNormal (R : ℝ) (p : Vec2) : Vec2 := R⁻¹ • p

private lemma ae_circle_normSq (R : ℝ) :
    ∀ᵐ p ∂circlePerimeterMeasure R, vec2NormSq p = R ^ 2 := by
  have hm : Measurable (fun s : ℝ =>
      (![R * Real.cos (s / R), R * Real.sin (s / R)] : Vec2)) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  rw [circlePerimeterMeasure, ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun continuous_normSq.measurable measurable_const)]
  filter_upwards with s
  simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (s / R)

theorem circlePerimeter_geometry {R : ℝ} (hR : 0 < R) :
    ∀ᵐ p ∂circlePerimeterMeasure R,
      vec2NormSq (circleWallNormal R p) = 1 ∧
      wallSupport (circleWallNormal R) p = R ∧ wallLever (circleWallNormal R) p = 0 := by
  filter_upwards [ae_circle_normSq R] with p hp
  have hh : wallSupport (circleWallNormal R) p = R := by
    unfold wallSupport circleWallNormal
    rw [dotProduct_smul, ← vec2NormSq, hp, smul_eq_mul]
    field_simp
  refine ⟨?_, hh, ?_⟩
  · unfold vec2NormSq
    rw [show circleWallNormal R p = R⁻¹ • p from rfl, smul_dotProduct]
    change R⁻¹ • wallSupport (circleWallNormal R) p = 1
    rw [hh, smul_eq_mul, inv_mul_cancel₀ hR.ne']
  · simp [wallLever, horizTangent, circleWallNormal, dotProduct, Fin.sum_univ_two]
    ring

private lemma circlePerimeter_ne_zero {R : ℝ} (hR : 0 < R) :
    circlePerimeterMeasure R ≠ 0 := by
  intro hz
  have h := circlePerimeterMeasure_univ hR
  simp only [hz, Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at h
  exact (show 0 < 2 * Real.pi * R by positivity).ne h

private lemma disk2_frontier_of_normSq {R : ℝ} (hR : 0 < R) {p : Vec2}
    (hp : vec2NormSq p = R ^ 2) : p ∈ frontier (disk2 R) := by
  have hm : MapsTo (fun s : ℝ => s • p) (Ioo (0 : ℝ) 1) (disk2 R) := by
    intro s hs
    change vec2NormSq (s • p) < R ^ 2
    rw [vec2NormSq, smul_dotProduct, dotProduct_smul, ← vec2NormSq, hp,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_lt_of_lt_one_left (by positivity) (by nlinarith [hs.1, hs.2])
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  refine ⟨by simpa using hm.closure (by fun_prop) h1, fun h => ?_⟩
  exact hp.not_lt (interior_subset h : p ∈ disk2 R)

/-- At arclength a.e. point the normal gives a supporting line of the disk. -/
theorem circlePerimeter_supporting_line {R : ℝ} (hR : 0 < R) :
    ∀ᵐ p ∂circlePerimeterMeasure R, p ∈ frontier (disk2 R) ∧
      ∀ q ∈ disk2 R, dotProduct q (circleWallNormal R p) < wallSupport (circleWallNormal R) p := by
  filter_upwards [ae_circle_normSq R, circlePerimeter_geometry hR] with p hp ⟨_, hh, _⟩
  refine ⟨disk2_frontier_of_normSq hR hp, ?_⟩
  intro q hq
  change vec2NormSq q < R ^ 2 at hq
  rw [hh, circleWallNormal, dotProduct_smul, smul_eq_mul, inv_mul_lt_iff₀ hR]
  have hd := vec2NormSq_nonneg (q - p)
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two, Pi.sub_apply] at hq hp hd ⊢
  nlinarith

/-- The maximum in the definition of R_max is attained on the closed disk. -/
theorem disk2_max_radius {R : ℝ} (hR : 0 < R) :
    IsGreatest (vec2Norm '' closure (disk2 R)) R := by
  constructor
  · have hp : vec2NormSq ![R, 0] = R ^ 2 := by
      simp [vec2NormSq, dotProduct, Fin.sum_univ_two, sq]
    exact ⟨![R, 0], (disk2_frontier_of_normSq hR hp).1, by rw [vec2Norm, hp, Real.sqrt_sq hR.le]⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hm : MapsTo vec2NormSq (disk2 R) (Iic (R ^ 2)) :=
      fun _ h => (show _ < R ^ 2 from h).le
    exact Real.sqrt_le_iff.mpr ⟨hR.le, hm.closure_left continuous_normSq isClosed_Iic hp⟩

/-- Theorem 1A on a circle, including the uniform margin and η⁺. -/
theorem theorem_1A_circle_perimeter {R : ℝ} (hR : 0 < R) (μw : ℝ) :
    let n := circleWallNormal R
    let ν := circlePerimeterMeasure R
    let lam := essSup (wallCornerRatio n μw) ν
    essInf (wallMargin n μw) ν = R ∧ lam = μw / R ∧ lam * R = μw := by
  have hm : wallMargin (circleWallNormal R) μw =ᵐ[circlePerimeterMeasure R] fun _ => R := by
    filter_upwards [circlePerimeter_geometry hR] with p ⟨_, hh, ht⟩
    simp [wallMargin, hh, ht]
  have hc : wallCornerRatio (circleWallNormal R) μw =ᵐ[circlePerimeterMeasure R]
      fun _ => μw / R := by
    filter_upwards [circlePerimeter_geometry hR] with p ⟨_, hh, ht⟩
    rw [wallCornerRatio, hh, ht, circle_corner_factor hR]
  dsimp only
  rw [essInf_congr_ae hm, essInf_const _ (circlePerimeter_ne_zero hR),
    essSup_congr_ae hc, essSup_const _ (circlePerimeter_ne_zero hR), div_mul_cancel₀ _ hR.ne']
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 2A uses the support alone. The centered circle gives η⁻ = μw. -/
theorem theorem_2A_circle_perimeter {R : ℝ} (hR : 0 < R) (μw : ℝ) :
    let h := essSup (wallSupport (circleWallNormal R)) (circlePerimeterMeasure R)
    h = R ∧ μw / h = μw / R ∧ μw / h * R = μw := by
  have hs : wallSupport (circleWallNormal R) =ᵐ[circlePerimeterMeasure R] fun _ => R := by
    filter_upwards [circlePerimeter_geometry hR] with _ hp using hp.2.1
  dsimp only
  rw [essSup_congr_ae hs, essSup_const _ (circlePerimeter_ne_zero hR), div_mul_cancel₀ _ hR.ne']
  exact ⟨rfl, rfl, rfl⟩

/-! ## Open faces tangent to a common incircle -/

/-- A line at distance `r` from the origin, with unit normal `u` and signed
arclength `s` measured from the point of tangency. -/
def tangentFace (r : ℝ) (u : Vec2) (s : ℝ) : Vec2 :=
  r • u + s • horizTangent u

lemma tangentFace_coordinates (r s : ℝ) {u : Vec2} (hu : vec2NormSq u = 1) :
    dotProduct (tangentFace r u s) u = r ∧
    dotProduct (tangentFace r u s) (horizTangent u) = s := by
  simp [vec2NormSq, tangentFace, dotProduct, horizTangent, Fin.sum_univ_two] at hu ⊢
  constructor
  · linear_combination r * hu
  · linear_combination s * hu

/-- Distances along a face agree with those on its parameter interval in the
Euclidean metric used by the silo theorems. -/
lemma tangentFace_distance (r s t : ℝ) {u : Vec2} (hu : vec2NormSq u = 1) :
    vec2Norm (tangentFace r u s - tangentFace r u t) = |s - t| := by
  rw [vec2Norm, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp [vec2NormSq, tangentFace, dotProduct, horizTangent, Fin.sum_univ_two] at hu ⊢
  linear_combination (s - t) ^ 2 * hu

private lemma measurableEmbedding_tangentFace (r : ℝ) {u : Vec2} (hu : vec2NormSq u = 1) :
    MeasurableEmbedding (tangentFace r u) := by
  have hl : Function.LeftInverse (fun p => dotProduct p (horizTangent u)) (tangentFace r u) :=
    fun s => (tangentFace_coordinates r s hu).2
  have hc : Continuous (fun p => dotProduct p (horizTangent u)) := by
    simp only [dotProduct, Fin.sum_univ_two]
    fun_prop
  exact (hl.isClosedEmbedding hc (by unfold tangentFace; fun_prop)).measurableEmbedding

section TangentFaces

variable {ι : Type*}

/-- Sum of arclengths of the indicated open faces. A polygon is represented
by listing each side once, with `lo i` and `hi i` its signed end coordinates. -/
def tangentFacesMeasure (r : ℝ) (u : ι → Vec2) (lo hi : ι → ℝ) : Measure Vec2 :=
  Measure.sum fun i => (volume.restrict (Ioo (lo i) (hi i))).map (tangentFace r (u i))

variable {r : ℝ} {u : ι → Vec2} {lo hi : ι → ℝ} {n : Vec2 → Vec2}

lemma ae_tangentFacesMeasure_iff [Finite ι] (hu : ∀ i, vec2NormSq (u i) = 1)
    {P : Vec2 → Prop} :
    (∀ᵐ p ∂tangentFacesMeasure r u lo hi, P p) ↔
    ∀ i, ∀ᵐ s ∂volume.restrict (Ioo (lo i) (hi i)), P (tangentFace r (u i) s) := by
  rw [tangentFacesMeasure, Measure.ae_sum_iff]
  exact forall_congr' fun i => (measurableEmbedding_tangentFace r (hu i)).ae_map_iff

lemma tangentFacesMeasure_ne_zero [Nonempty ι] (hu : ∀ i, vec2NormSq (u i) = 1)
    (hlen : ∀ i, lo i < hi i) : tangentFacesMeasure r u lo hi ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro he
  have hi0 := Measure.sum_eq_zero.mp he i
  have hm := (measurableEmbedding_tangentFace r (hu i)).measurable.aemeasurable
    (μ := volume.restrict (Ioo (lo i) (hi i)))
  have hz := Measure.restrict_eq_zero.mp ((Measure.map_eq_zero_iff hm).mp hi0)
  exact ((Measure.measure_Ioo_pos volume).mpr (hlen i)).ne' hz

/-- The normals on the relative interiors suffice. Values at vertices are immaterial. -/
theorem tangentFaces_geometry [Finite ι] (hu : ∀ i, vec2NormSq (u i) = 1)
    (hn : ∀ i, ∀ s ∈ Ioo (lo i) (hi i), n (tangentFace r (u i) s) = u i) :
    ∀ᵐ p ∂tangentFacesMeasure r u lo hi, vec2NormSq (n p) = 1 ∧ wallSupport n p = r := by
  rw [ae_tangentFacesMeasure_iff hu]
  intro i
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [wallSupport, hn i s hs]
  exact ⟨hu i, (tangentFace_coordinates r s (hu i)).1⟩

/-- Theorem 2A for a centered circumscribed polygon of inradius `r`. Only the
face data enter the support calculation. The factor multiplying λ⁻ is the
chosen circumradius `Rmax`, and there is no restriction on the corner angles. -/
theorem theorem_2A_circumscribed_polygon_perimeter [Finite ι] [Nonempty ι]
    (hr : 0 < r) (hu : ∀ i, vec2NormSq (u i) = 1) (hlen : ∀ i, lo i < hi i)
    (hn : ∀ i, ∀ s ∈ Ioo (lo i) (hi i), n (tangentFace r (u i) s) = u i)
    (μw Rmax : ℝ) :
    let h := essSup (wallSupport n) (tangentFacesMeasure r u lo hi)
    h = r ∧ 0 < h ∧ μw / h = μw / r ∧ μw / h * Rmax = μw * Rmax / r := by
  have hs : wallSupport n =ᵐ[tangentFacesMeasure r u lo hi] fun _ => r := by
    filter_upwards [tangentFaces_geometry hu hn] with _ hp using hp.2
  dsimp only
  rw [essSup_congr_ae hs, essSup_const _ (tangentFacesMeasure_ne_zero hu hlen)]
  exact ⟨rfl, hr, rfl, div_mul_eq_mul_div _ _ _⟩

end TangentFaces

/-! ## Centered square of side length 2a -/

/-- Interior of the centered square with half-side `a`. -/
def centeredSquare (a : ℝ) : Set Vec2 := univ.pi fun _ => Ioo (-a) a

/-- The four normals, in counterclockwise order from the right face. -/
def squareFaceNormal : Fin 4 → Vec2 := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- Outward normal on open faces. The convention at a vertex is irrelevant. -/
def squareWallNormal (a : ℝ) (p : Vec2) : Vec2 :=
  if p 0 = a then ![1, 0] else if p 0 = -a then ![-1, 0]
  else if p 1 = a then ![0, 1] else ![0, -1]

/-- Arclength on the four open sides, each parametrized on `(-a,a)`. -/
def squarePerimeterMeasure (a : ℝ) : Measure Vec2 :=
  tangentFacesMeasure a squareFaceNormal (fun _ => -a) (fun _ => a)

lemma squareFaceNormal_unit (i : Fin 4) : vec2NormSq (squareFaceNormal i) = 1 := by
  fin_cases i <;> norm_num [squareFaceNormal, vec2NormSq, dotProduct, Fin.sum_univ_two]

/-- The four open faces have total length `8a`. -/
lemma squarePerimeterMeasure_univ {a : ℝ} (ha : 0 < a) :
    (squarePerimeterMeasure a).real univ = 8 * a := by
  have hm (i : Fin 4) :
      ((volume.restrict (Ioo (-a) a)).map (tangentFace a (squareFaceNormal i))) univ =
        ENNReal.ofReal (a - -a) := by
    rw [Measure.map_apply (measurableEmbedding_tangentFace a (squareFaceNormal_unit i)).measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [squarePerimeterMeasure, tangentFacesMeasure, Measure.real,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [hm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

lemma squareWallNormal_face {a : ℝ} (i : Fin 4) (s : ℝ) (hs : s ∈ Ioo (-a) a) :
    squareWallNormal a (tangentFace a (squareFaceNormal i) s) = squareFaceNormal i := by
  obtain ⟨hl, hu⟩ := hs
  have hneg : -s ≠ a := by linarith
  fin_cases i <;> simp [squareWallNormal, squareFaceNormal, tangentFace, horizTangent,
    (hl.trans hu).ne, hu.ne, hl.ne', hneg]

lemma squarePerimeter_geometry {a : ℝ} :
    ∀ᵐ p ∂squarePerimeterMeasure a,
      vec2NormSq (squareWallNormal a p) = 1 ∧ wallSupport (squareWallNormal a) p = a ∧
      |wallLever (squareWallNormal a) p| < a := by
  rw [squarePerimeterMeasure, ae_tangentFacesMeasure_iff squareFaceNormal_unit]
  intro i
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [wallSupport, wallLever, squareWallNormal_face i s hs]
  obtain ⟨hh, ht⟩ := tangentFace_coordinates a s (squareFaceNormal_unit i)
  exact ⟨squareFaceNormal_unit i, hh, by rw [ht]; exact abs_lt.mpr hs⟩

/-- The wall coordinates on every open face have the same distribution up to
the common factor four. In particular, a perimeter a.e. assertion about them
is equivalent to a length a.e. assertion on one open interval. -/
lemma ae_squarePerimeter_iff {a : ℝ} {P : ℝ → ℝ → Prop} :
    (∀ᵐ p ∂squarePerimeterMeasure a,
      P (wallSupport (squareWallNormal a) p) (wallLever (squareWallNormal a) p)) ↔
    ∀ᵐ s ∂volume.restrict (Ioo (-a) a), P a s := by
  rw [squarePerimeterMeasure, ae_tangentFacesMeasure_iff squareFaceNormal_unit]
  have he (i : Fin 4) (s : ℝ) (hs : s ∈ Ioo (-a) a) :
      let p := tangentFace a (squareFaceNormal i) s
      wallSupport (squareWallNormal a) p = a ∧ wallLever (squareWallNormal a) p = s := by
    dsimp only [wallSupport, wallLever]
    rw [squareWallNormal_face i s hs]
    exact tangentFace_coordinates a s (squareFaceNormal_unit i)
  constructor
  · intro h
    filter_upwards [h 0, ae_restrict_mem measurableSet_Ioo] with s hp hs
    rwa [(he 0 s hs).1, (he 0 s hs).2] at hp
  · intro h i
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with s hp hs
    rwa [(he i s hs).1, (he i s hs).2]

lemma mem_centeredSquare {a : ℝ} {p : Vec2} :
    p ∈ centeredSquare a ↔ |p 0| < a ∧ |p 1| < a := by
  simp only [centeredSquare, Set.mem_pi, mem_univ, true_implies, Fin.forall_fin_two, mem_Ioo, abs_lt]

lemma mem_closure_centeredSquare {a : ℝ} (ha : 0 < a) {p : Vec2} :
    p ∈ closure (centeredSquare a) ↔ |p 0| ≤ a ∧ |p 1| ≤ a := by
  have hlt : -a < a := by linarith
  simp only [centeredSquare, closure_pi_set, closure_Ioo hlt.ne, Set.mem_pi, mem_univ,
    true_implies, Fin.forall_fin_two, mem_Icc, abs_le]

/-- Each open face lies on the frontier and its normal points out of the square. -/
theorem squarePerimeter_supporting_line {a : ℝ} (ha : 0 < a) :
    ∀ᵐ p ∂squarePerimeterMeasure a, p ∈ frontier (centeredSquare a) ∧
      ∀ q ∈ centeredSquare a,
        dotProduct q (squareWallNormal a p) < wallSupport (squareWallNormal a) p := by
  rw [squarePerimeterMeasure, ae_tangentFacesMeasure_iff squareFaceNormal_unit]
  intro i
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs' : |s| < a := abs_lt.mpr hs
  constructor
  · constructor
    · rw [mem_closure_centeredSquare ha]
      fin_cases i <;> simp [squareFaceNormal, tangentFace, horizTangent, abs_of_pos ha, hs'.le]
    · intro h
      have hmem := mem_centeredSquare.mp (interior_subset h)
      fin_cases i <;> simp [squareFaceNormal, tangentFace, horizTangent, abs_of_pos ha] at hmem
  · intro q hq
    rw [wallSupport, squareWallNormal_face i s hs,
      (tangentFace_coordinates a s (squareFaceNormal_unit i)).1]
    obtain ⟨hx, hy⟩ := mem_centeredSquare.mp hq
    fin_cases i <;> simp [squareFaceNormal, dotProduct, Fin.sum_univ_two] <;>
      linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2, (abs_lt.mp hy).1, (abs_lt.mp hy).2]

/-- The Euclidean maximum radius is realized at a vertex in the closure. -/
theorem centeredSquare_max_radius {a : ℝ} (ha : 0 < a) :
    IsGreatest (vec2Norm '' closure (centeredSquare a)) (Real.sqrt 2 * a) := by
  have he : Real.sqrt (2 * a ^ 2) = Real.sqrt 2 * a := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq ha.le]
  constructor
  · refine ⟨![a, a], (mem_closure_centeredSquare ha).mpr (by simp [abs_of_pos ha]), ?_⟩
    rw [← he, vec2Norm]
    congr 1
    simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
    ring
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hx, hy⟩ := (mem_closure_centeredSquare ha).mp hp
    rw [← he, vec2Norm]
    apply Real.sqrt_le_sqrt
    simp only [vec2NormSq, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self a)), sq_le_sq.mpr (hy.trans (le_abs_self a))]

/-- Theorem 2A on the square. Its support and η⁻ do not need `μw < 1`. -/
theorem theorem_2A_square_perimeter {a : ℝ} (ha : 0 < a) (μw : ℝ) :
    let h := essSup (wallSupport (squareWallNormal a)) (squarePerimeterMeasure a)
    h = a ∧ μw / h = μw / a ∧ μw / h * (Real.sqrt 2 * a) = Real.sqrt 2 * μw := by
  have hh := (theorem_2A_circumscribed_polygon_perimeter
    (lo := fun _ => -a) (hi := fun _ => a) (n := squareWallNormal a)
    ha squareFaceNormal_unit (fun _ => by linarith) squareWallNormal_face μw (Real.sqrt 2 * a)).1
  dsimp only [squarePerimeterMeasure]
  rw [hh]
  refine ⟨rfl, rfl, ?_⟩
  field_simp

/-- A continuous comparison of wall coordinates valid a.e. on the open sides
extends to both one-sided limits at the vertices. No value of the normal at a
vertex is used. -/
lemma squarePerimeter_le_iff {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (f a) (Icc (-a) a)) (hg : ContinuousOn (g a) (Icc (-a) a)) :
    (∀ᵐ p ∂squarePerimeterMeasure a,
      f (wallSupport (squareWallNormal a) p) (wallLever (squareWallNormal a) p) ≤
      g (wallSupport (squareWallNormal a) p) (wallLever (squareWallNormal a) p)) ↔
    ∀ s ∈ Icc (-a) a, f a s ≤ g a s := by
  rw [ae_squarePerimeter_iff (P := fun h t => f h t ≤ g h t), restrict_Ioo_eq_restrict_Icc]
  constructor
  · intro h s hs
    have he : (fun x => min (f a x) (g a x)) =ᵐ[volume.restrict (Icc (-a) a)] f a := by
      filter_upwards [h] with x hx using min_eq_left hx
    exact min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume (by linarith : -a ≠ a)
      he (hf.inf hg) hf hs)
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using h s hs

/-- Sharp essential infimum of the margin, also for friction at or above the cutoff. -/
theorem squarePerimeter_margin {a μw : ℝ} (ha : 0 < a) (hμ : 0 ≤ μw) :
    essInf (wallMargin (squareWallNormal a) μw) (squarePerimeterMeasure a) = a * (1 - μw) := by
  have hb (c : ℝ) :
      (∀ᵐ p ∂squarePerimeterMeasure a, c ≤ wallMargin (squareWallNormal a) μw p) ↔
      ∀ s ∈ Icc (-a) a, c ≤ a - μw * |s| :=
    squarePerimeter_le_iff ha (f := fun _ _ => c) (g := fun h t => h - μw * |t|)
      continuousOn_const (by fun_prop)
  change sSup {c : ℝ | ∀ᵐ p ∂squarePerimeterMeasure a, c ≤ wallMargin (squareWallNormal a) μw p} = _
  apply IsGreatest.csSup_eq
  constructor
  · apply (hb _).mpr
    intro s hs
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr hs) hμ]
  · intro c hc
    have h := (hb c).mp hc a (right_mem_Icc.mpr (by linarith))
    rw [abs_of_pos ha] at h
    linarith

/-- Exact geometric cutoff in Theorem 1A for the square. -/
theorem squarePerimeter_margin_pos_iff {a μw : ℝ} (ha : 0 < a) (hμ : 0 ≤ μw) :
    0 < essInf (wallMargin (squareWallNormal a) μw) (squarePerimeterMeasure a) ↔ μw < 1 := by
  rw [squarePerimeter_margin ha hμ, mul_pos_iff_of_pos_left ha, sub_pos]

private lemma square_corner_continuous {a μw : ℝ} (ha : 0 < a) (hμ : 0 ≤ μw) (hμ1 : μw < 1) :
    ContinuousOn (fun s => μw / Real.sqrt (a ^ 2 - μw ^ 2 * s ^ 2)) (Icc (-a) a) := by
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro s hs
  have hs2 : s ^ 2 ≤ a ^ 2 := sq_le_sq.mpr ((abs_le.mpr hs).trans (le_abs_self a))
  have hlt : μw ^ 2 < 1 := by nlinarith
  have hpos : μw ^ 2 * s ^ 2 < a ^ 2 := calc
    _ ≤ μw ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
    _ < 1 * a ^ 2 := mul_lt_mul_of_pos_right hlt (by positivity)
    _ = a ^ 2 := one_mul _
  exact (Real.sqrt_pos.mpr (sub_pos.mpr hpos)).ne'

/-- Every a.e. upper bound must bound the continuous limit as the signed lever
approaches `a`. Thus even with the corners deleted the least a.e. bound is exact. -/
theorem squarePerimeter_corner_le_iff {a μw : ℝ} (ha : 0 < a) (hμ : 0 ≤ μw) (hμ1 : μw < 1)
    (c : ℝ) :
    (∀ᵐ p ∂squarePerimeterMeasure a, wallCornerRatio (squareWallNormal a) μw p ≤ c) ↔
      μw / (a * Real.sqrt (1 - μw ^ 2)) ≤ c := by
  have hb :
      (∀ᵐ p ∂squarePerimeterMeasure a, wallCornerRatio (squareWallNormal a) μw p ≤ c) ↔
      ∀ s ∈ Icc (-a) a, μw / Real.sqrt (a ^ 2 - μw ^ 2 * s ^ 2) ≤ c :=
    squarePerimeter_le_iff ha (f := fun h t => μw / Real.sqrt (h ^ 2 - μw ^ 2 * t ^ 2))
      (g := fun _ _ => c) (square_corner_continuous ha hμ hμ1) continuousOn_const
  rw [hb]
  constructor
  · intro hc
    have h := hc a (right_mem_Icc.mpr (by linarith))
    rwa [show a ^ 2 - μw ^ 2 * a ^ 2 = a ^ 2 * (1 - μw ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le] at h
  · intro hc s hs
    exact (square_corner_factor ha hμ hμ1 (abs_le.mpr hs)).1.trans hc

/-- Every strictly smaller candidate fails on a set of positive arclength. -/
theorem squarePerimeter_corner_superlevel_pos {a μw c : ℝ}
    (ha : 0 < a) (hμ : 0 ≤ μw) (hμ1 : μw < 1)
    (hc : c < μw / (a * Real.sqrt (1 - μw ^ 2))) :
    0 < squarePerimeterMeasure a {p | c < wallCornerRatio (squareWallNormal a) μw p} := by
  have h := mt (squarePerimeter_corner_le_iff ha hμ hμ1 c).mp hc.not_ge
  simpa only [ae_iff, not_le, pos_iff_ne_zero] using h

theorem squarePerimeter_corner_essSup {a μw : ℝ} (ha : 0 < a) (hμ : 0 ≤ μw) (hμ1 : μw < 1) :
    essSup (wallCornerRatio (squareWallNormal a) μw) (squarePerimeterMeasure a) =
      μw / (a * Real.sqrt (1 - μw ^ 2)) := by
  change sInf {c : ℝ | ∀ᵐ p ∂squarePerimeterMeasure a,
    wallCornerRatio (squareWallNormal a) μw p ≤ c} = _
  simp_rw [squarePerimeter_corner_le_iff ha hμ hμ1]
  exact csInf_Ici

/-- Theorem 1A on the centered square, including the positive margin, λ⁺ and η⁺. -/
theorem theorem_1A_square_perimeter {a μw : ℝ} (ha : 0 < a) (hμ : 0 ≤ μw) (hμ1 : μw < 1) :
    let n := squareWallNormal a
    let ν := squarePerimeterMeasure a
    let lam := essSup (wallCornerRatio n μw) ν
    0 < essInf (wallMargin n μw) ν ∧
    lam = μw / (a * Real.sqrt (1 - μw ^ 2)) ∧
    lam * (Real.sqrt 2 * a) = Real.sqrt 2 * μw / Real.sqrt (1 - μw ^ 2) := by
  dsimp only
  rw [squarePerimeter_corner_essSup ha hμ hμ1]
  exact ⟨(squarePerimeter_margin_pos_iff ha hμ).mpr hμ1, rfl,
    (square_corner_factor ha hμ hμ1 (abs_of_pos ha).le).2⟩

end GranularArching
