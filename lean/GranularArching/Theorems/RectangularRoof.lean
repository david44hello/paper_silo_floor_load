-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.GeometryIntegrals
public import GranularArching.Theorems.SiloFloor

/-!
# Theorem 1B for rectangles and squares

Compute the Euclidean distance to the four sides and integrate the eikonal height by
layer cake. At the threshold depth the top cap can contain an entire line segment,
but has area zero. Thus the deep floor bounds require no extra condition on the top load.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace GranularArching

/-- Open rectangle with side lengths `a` and `b` and lower left corner at the origin. -/
def rectangle2 (a b : ℝ) : Set Vec2 :=
  Set.univ.pi fun i : Fin 2 => Ioo (0 : ℝ) (![a, b] i)

lemma mem_rectangle2 {a b : ℝ} {p : Vec2} :
    p ∈ rectangle2 a b ↔ p 0 ∈ Ioo 0 a ∧ p 1 ∈ Ioo 0 b := by
  simp [rectangle2, Fin.forall_fin_two]

lemma isOpen_rectangle2 (a b : ℝ) : IsOpen (rectangle2 a b) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

lemma volume_rectangle2 (a b : ℝ) :
    volume (rectangle2 a b) = ENNReal.ofReal a * ENNReal.ofReal b := by
  rw [rectangle2, volume_pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Ioo]

lemma volume_rectangle2_ne_top (a b : ℝ) : volume (rectangle2 a b) ≠ ⊤ := by
  rw [volume_rectangle2]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma mem_frontier_rectangle2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q : Vec2} :
    q ∈ frontier (rectangle2 a b) ↔
      (q 0 ∈ Icc 0 a ∧ q 1 ∈ Icc 0 b) ∧ q ∉ rectangle2 a b := by
  rw [frontier, (isOpen_rectangle2 a b).interior_eq, mem_sdiff]
  simp [rectangle2, closure_pi_set, Fin.forall_fin_two, closure_Ioo ha.ne, closure_Ioo hb.ne]

/-- The Euclidean distance to the frontier is the least of the four side distances. -/
lemma distBoundary_rectangle2 {a b : ℝ} {p : Vec2} (hp : p ∈ rectangle2 a b) :
    distBoundary (rectangle2 a b) p =
      min (min (p 0) (a - p 0)) (min (p 1) (b - p 1)) := by
  obtain ⟨⟨hx, hxa⟩, ⟨hy, hyb⟩⟩ := mem_rectangle2.mp hp
  have ha := hx.trans hxa
  have hb := hy.trans hyb
  have hleft : ![0, p 1] ∈ frontier (rectangle2 a b) := by
    simp [mem_frontier_rectangle2 ha hb, mem_rectangle2, ha.le, hy.le, hyb.le]
  have hright : ![a, p 1] ∈ frontier (rectangle2 a b) := by
    simp [mem_frontier_rectangle2 ha hb, mem_rectangle2, ha.le, hy.le, hyb.le]
  have hbottom : ![p 0, 0] ∈ frontier (rectangle2 a b) := by
    simp [mem_frontier_rectangle2 ha hb, mem_rectangle2, hb.le, hx.le, hxa.le]
  have htop : ![p 0, b] ∈ frontier (rectangle2 a b) := by
    simp [mem_frontier_rectangle2 ha hb, mem_rectangle2, hb.le, hx.le, hxa.le]
  have hub {q : Vec2} (hq : q ∈ frontier (rectangle2 a b)) :
      distBoundary (rectangle2 a b) p ≤
        dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) :=
    Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hq)
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq,
        abs_of_pos hx] using hub hleft
    · simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq,
        abs_of_neg (sub_neg.mpr hxa)] using hub hright
    · simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq,
        abs_of_pos hy] using hub hbottom
    · simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq,
        abs_of_neg (sub_neg.mpr hyb)] using hub htop
  · unfold distBoundary
    rw [Metric.le_infDist ⟨_, mem_image_of_mem _ hleft⟩]
    rintro _ ⟨q, hq, rfl⟩
    by_contra! hlt
    simp only [lt_min_iff] at hlt
    have hd (i : Fin 2) : |p i - q i| ≤
        dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) := by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) i
    apply ((mem_frontier_rectangle2 ha hb).mp hq).2
    rw [mem_rectangle2]
    exact ⟨⟨by linarith [(abs_le.mp (hd 0)).2, hlt.1.1],
            by linarith [(abs_le.mp (hd 0)).1, hlt.1.2]⟩,
           ⟨by linarith [(abs_le.mp (hd 1)).2, hlt.2.1],
            by linarith [(abs_le.mp (hd 1)).1, hlt.2.2]⟩⟩

/-- Eroding the open rectangle by distance `t` moves each of the four sides in by `t`. -/
lemma superlevel_distBoundary_rectangle2 {a b t : ℝ} (ht : 0 ≤ t) :
    {p : Vec2 | t < distBoundary (rectangle2 a b) p} ∩ rectangle2 a b =
      Set.univ.pi fun i : Fin 2 => Ioo t (![a, b] i - t) := by
  ext p
  rw [mem_inter_iff, mem_ofPred_eq]
  simp only [mem_pi, mem_univ, true_imp_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Ioo]
  constructor
  · rintro ⟨hd, hp⟩
    rw [distBoundary_rectangle2 hp] at hd
    simp only [lt_min_iff] at hd
    exact ⟨⟨hd.1.1, by linarith [hd.1.2]⟩, ⟨hd.2.1, by linarith [hd.2.2]⟩⟩
  · rintro ⟨⟨hx, hxa⟩, ⟨hy, hyb⟩⟩
    have hp : p ∈ rectangle2 a b :=
      mem_rectangle2.mpr ⟨⟨ht.trans_lt hx, by linarith⟩, ⟨ht.trans_lt hy, by linarith⟩⟩
    refine ⟨?_, hp⟩
    rw [distBoundary_rectangle2 hp]
    exact lt_min (lt_min hx (by linarith)) (lt_min hy (by linarith))

/-- Exact layer area, including the empty layers above the inradius. -/
lemma volume_superlevel_distBoundary_rectangle2 {a b t : ℝ} (ht : 0 ≤ t) :
    (volume.restrict (rectangle2 a b)) {p | t < distBoundary (rectangle2 a b) p} =
      ENNReal.ofReal (a - 2 * t) * ENNReal.ofReal (b - 2 * t) := by
  rw [Measure.restrict_apply' (isOpen_rectangle2 a b).measurableSet,
    superlevel_distBoundary_rectangle2 ht, volume_pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Ioo, sub_sub, two_mul]

/-- Once `H tan φ ≥ a / 2`, the cap lies on the line `x = a / 2` and has zero area. -/
lemma volume_eikonalCapProj_rectangle2 {a b H φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : a / 2 / Real.tan φ ≤ H) :
    volume (eikonalCapProj (rectangle2 a b) H φ) = 0 := by
  have hnull : volume {p : Vec2 | p 0 = a / 2} = 0 :=
    Measure.pi_eval_preimage_null (fun _ : Fin 2 => (volume : Measure ℝ)) (i := 0)
      (measure_singleton (a / 2))
  refine measure_mono_null ?_ hnull
  rintro p ⟨hp, hn⟩
  have hd : H * Real.tan φ ≤ distBoundary (rectangle2 a b) p :=
    le_of_not_gt fun hlt => hn ⟨hp, hlt⟩
  have h := ((div_le_iff₀ (tan_pos_of_mem_Ioo hφ)).mp hdeep).trans hd
  rw [distBoundary_rectangle2 hp] at h
  simp only [le_min_iff] at h
  obtain ⟨⟨hx, hxa⟩, _⟩ := h
  exact le_antisymm (by linarith) hx

lemma volume_real_eikonalRoofProj_rectangle2 {a b H φ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : a / 2 / Real.tan φ ≤ H) :
    volume.real (eikonalRoofProj (rectangle2 a b) H φ) = a * b := by
  have hsub : eikonalRoofProj (rectangle2 a b) H φ ⊆ rectangle2 a b := fun _ hp => hp.1
  rw [Measure.real, measure_eq_measure_of_null_sdiff hsub
    (volume_eikonalCapProj_rectangle2 hφ hdeep), volume_rectangle2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (ha.le.trans hab)]

/-- For any nonnegative depth, horizontal distance layers stop at the smaller of
the inradius and `H tan φ`. -/
lemma integral_eikonalHeight_rectangle2_layers {a b H φ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    ∫ p in rectangle2 a b, eikonalHeight (rectangle2 a b) H φ p =
      ∫ t in (0 : ℝ)..min (a / 2) (H * Real.tan φ),
        (a - 2 * t) * (b - 2 * t) / Real.tan φ := by
  have htan := tan_pos_of_mem_Ioo hφ
  let r := H * Real.tan φ
  have hr : 0 ≤ r := mul_nonneg hH htan.le
  let f := fun p => min r (distBoundary (rectangle2 a b) p)
  have hheight : eikonalHeight (rectangle2 a b) H φ = fun p => f p / Real.tan φ := by
    funext p
    simp only [eikonalHeight, f, r, ← min_div_div_right htan.le, mul_div_cancel_right₀ _ htan.ne']
  have hnn (p : Vec2) : 0 ≤ f p := le_min hr Metric.infDist_nonneg
  have hcont : Continuous f :=
    continuous_const.min ((Metric.continuous_infDist_pt _).comp
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)))
  have hint : Integrable f (volume.restrict (rectangle2 a b)) := by
    refine Integrable.mono' (integrableOn_const (C := r) (hs := volume_rectangle2_ne_top a b))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hnn p)]
    exact min_le_left _ _
  have hslice : ∀ t ∈ Ioi (0 : ℝ), (volume.restrict (rectangle2 a b)).real {p | t < f p} =
      (Iio (min (a / 2) r)).indicator (fun t => (a - 2 * t) * (b - 2 * t)) t := by
    intro t ht
    by_cases htr : t < r
    · have hset : {p | t < f p} = {p | t < distBoundary (rectangle2 a b) p} := by
        simp [f, lt_min_iff, htr]
      rw [Measure.real, hset, volume_superlevel_distBoundary_rectangle2 (mem_Ioi.mp ht).le]
      by_cases hta : t < a / 2
      · rw [indicator_of_mem (show t ∈ Iio (min (a / 2) r) from lt_min hta htr),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ a - 2 * t),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ b - 2 * t)]
      · simp [indicator, lt_min_iff, hta, ENNReal.ofReal_eq_zero.mpr (by linarith : a - 2 * t ≤ 0)]
    · simp [f, indicator, lt_min_iff, htr]
  have hlim : 0 ≤ min (a / 2) r := le_min (by positivity) hr
  rw [hheight, MeasureTheory.integral_div, intervalIntegral.integral_div,
    hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hnn),
    setIntegral_congr_fun measurableSet_Ioi hslice, setIntegral_indicator measurableSet_Iio,
    show Ioi (0 : ℝ) ∩ Iio (min (a / 2) r) = Ioo (0 : ℝ) (min (a / 2) r) from rfl,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlim]

/-- Exact two-dimensional integral of the deep rectangular eikonal height. -/
lemma integral_eikonalHeight_rectangle2 {a b H φ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : a / 2 / Real.tan φ ≤ H) :
    ∫ p in rectangle2 a b, eikonalHeight (rectangle2 a b) H φ p =
      ((1 / 4 : ℝ) * a ^ 2 * b - (1 / 12 : ℝ) * a ^ 3) / Real.tan φ := by
  have htan := tan_pos_of_mem_Ioo hφ
  have hH : 0 ≤ H := le_trans (by positivity) hdeep
  rw [integral_eikonalHeight_rectangle2_layers ha.le hab hH hφ,
    min_eq_left ((div_le_iff₀ htan).mp hdeep)]
  exact eikonal_volume_rectangle_and_square.1

/-- Exact volume of the deep square pyramid of side `L`. -/
lemma integral_eikonalHeight_square {L H φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : L / 2 / Real.tan φ ≤ H) :
    ∫ p in rectangle2 L L, eikonalHeight (rectangle2 L L) H φ p =
      (1 / 6 : ℝ) * L ^ 3 / Real.tan φ := by
  rw [integral_eikonalHeight_rectangle2 hL le_rfl hφ hdeep]
  ring

/-- Theorem 1B on a deep rectangle, retaining the cohesive correction for the full area. -/
theorem theorem_1B_rectangle_floor
    {a b H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (ha : 0 < a) (hab : a ≤ b) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : a / 2 / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (rectangle2 a b) H φ c σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ))
      (eikonalSolid (rectangle2 a b) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x))
      (eikonalBoundaryMeasure (rectangle2 a b) H φ)) :
    bottomForce (rectangle2 a b) H t_n ≥
      ρ * g / Real.tan φ * ((1 / 4 : ℝ) * a ^ 2 * b - (1 / 12 : ℝ) * a ^ 3) -
        c / Real.tan φ * (a * b) := by
  have htan := tan_pos_of_mem_Ioo hφ
  have hH : 0 ≤ H := le_trans (by positivity) hdeep
  have hfloor := theorem_1B_eikonal_floor hH hφ (isOpen_rectangle2 a b).measurableSet
    (volume_rectangle2_ne_top a b) hEik hInt_div hInt_bdy
  have hcap : (∫ p in eikonalCapProj (rectangle2 a b) H φ, -(t_n (mkVec3 p 0) 2)) = 0 := by
    rw [Measure.restrict_eq_zero.mpr (volume_eikonalCapProj_rectangle2 hφ hdeep)]
    simp
  rw [integral_eikonalHeight_rectangle2 ha hab hφ hdeep, hcap, add_zero,
    volume_real_eikonalRoofProj_rectangle2 ha hab hφ hdeep] at hfloor
  calc
    bottomForce (rectangle2 a b) H t_n ≥ _ := hfloor
    _ = _ := by ring

/-- Theorem 1B for a deep cohesionless rectangle of arbitrary real sides `0 < a ≤ b`. -/
theorem theorem_1B_rectangle_floor_cohesionless
    {a b H ρ g φ : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (ha : 0 < a) (hab : a ≤ b) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : a / 2 / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (rectangle2 a b) H φ 0 σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ))
      (eikonalSolid (rectangle2 a b) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x))
      (eikonalBoundaryMeasure (rectangle2 a b) H φ)) :
    bottomForce (rectangle2 a b) H t_n ≥
      ρ * g / Real.tan φ * ((1 / 4 : ℝ) * a ^ 2 * b - (1 / 12 : ℝ) * a ^ 3) := by
  simpa only [zero_div, zero_mul, sub_zero] using
    theorem_1B_rectangle_floor ha hab hφ hdeep hEik hInt_div hInt_bdy

/-- Theorem 1B for a deep square. With positive weight density, zero bottom support
forces the critical span condition `L ≤ 6 c / (ρ g)`. -/
theorem theorem_1B_square_floor
    {L H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hL : 0 < L) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : L / 2 / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (rectangle2 L L) H φ c σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ))
      (eikonalSolid (rectangle2 L L) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x))
      (eikonalBoundaryMeasure (rectangle2 L L) H φ)) :
    bottomForce (rectangle2 L L) H t_n ≥
      L ^ 2 / Real.tan φ * ((1 / 6 : ℝ) * ρ * g * L - c) ∧
    (0 < ρ * g → bottomForce (rectangle2 L L) H t_n = 0 → L ≤ 6 * c / (ρ * g)) := by
  have hfloor : bottomForce (rectangle2 L L) H t_n ≥
      L ^ 2 / Real.tan φ * ((1 / 6 : ℝ) * ρ * g * L - c) := by
    calc
      bottomForce (rectangle2 L L) H t_n ≥ _ :=
        theorem_1B_rectangle_floor hL le_rfl hφ hdeep hEik hInt_div hInt_bdy
      _ = _ := by ring
  refine ⟨hfloor, ?_⟩
  intro hρg hzero
  rw [hzero] at hfloor
  have hfac : 0 < L ^ 2 / Real.tan φ := div_pos (pow_pos hL _) (tan_pos_of_mem_Ioo hφ)
  have hspan := nonpos_of_mul_nonpos_right hfloor hfac
  rw [le_div_iff₀ hρg]
  linarith only [hspan]

/-- Theorem 1B for a deep cohesionless square of side `L`. -/
theorem theorem_1B_square_floor_cohesionless
    {L H ρ g φ : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hL : 0 < L) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : L / 2 / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (rectangle2 L L) H φ 0 σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ))
      (eikonalSolid (rectangle2 L L) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x))
      (eikonalBoundaryMeasure (rectangle2 L L) H φ)) :
    bottomForce (rectangle2 L L) H t_n ≥ (1 / 6 : ℝ) * ρ * g * L ^ 3 / Real.tan φ := by
  calc
    bottomForce (rectangle2 L L) H t_n ≥ _ :=
      (theorem_1B_square_floor hL hφ hdeep hEik hInt_div hInt_bdy).1
    _ = _ := by ring

end GranularArching
