-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.VolumeHelpers
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exact Euclidean Eikonal Distance and Cone Volume on a Circular Disk

Proves from first principles in Mathlib (using true Euclidean `ℓ²` distance `distBoundary`
and layer-cake integration + `volume_disk2`):
1. `distBoundary_disk2`: for `R > 0` and `p ∈ disk2 R`, `distBoundary (disk2 R) p = R - vec2Norm p`.
2. `volume_eikonalCapProj_disk2` and `volume_real_eikonalRoofProj_disk2`: for `H ≥ R / tan φ`,
   the cap has measure zero and `volume.real (eikonalRoofProj (disk2 R) H φ) = π R²`.
3. `integral_eikonalHeight_disk2`: for `H ≥ R / tan φ`,
   `∫ p in disk2 R, eikonalHeight (disk2 R) H φ p = (1 / 3) π R³ / tan φ`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace GranularArching

private lemma vec2NormSq_nonneg' (p : Vec2) : 0 ≤ vec2NormSq p := by
  unfold vec2NormSq dotProduct
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

private lemma vec2Norm_nonneg' (p : Vec2) : 0 ≤ vec2Norm p :=
  Real.sqrt_nonneg _

private lemma vec2Norm_sq' (p : Vec2) : vec2Norm p ^ 2 = vec2NormSq p :=
  Real.sq_sqrt (vec2NormSq_nonneg' p)

private lemma eq_zero_of_vec2Norm_eq_zero {p : Vec2} (hp0 : vec2Norm p = 0) : p = 0 := by
  have hsq : vec2NormSq p = 0 := by
    have := vec2Norm_sq' p; rw [hp0] at this; linarith
  unfold vec2NormSq dotProduct at hsq
  simp only [Fin.sum_univ_two] at hsq
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma toLp_norm_eq_vec2Norm (p : Vec2) :
    ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))‖ = vec2Norm p := by
  unfold vec2Norm
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  congr 1
  simp [vec2NormSq, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq]

private lemma toLp_dist_eq_vec2Norm (p q : Vec2) :
    dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) = vec2Norm (p - q) := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, toLp_norm_eq_vec2Norm]

private lemma frontier_disk2 {R : ℝ} (hR : 0 < R) :
    frontier (disk2 R) = {q : Vec2 | vec2Norm q = R} := by
  let hhomeo : Homeomorph Vec2 (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph
  have hhomeo_apply : ∀ p : Vec2, hhomeo p = WithLp.toLp 2 p := fun _ => rfl
  have hpre : hhomeo ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R = disk2 R := by
    ext p
    simp only [Set.mem_preimage, hhomeo_apply, Metric.mem_ball, dist_zero_right, disk2,
      Set.mem_ofPred_eq, toLp_norm_eq_vec2Norm]
    constructor
    · intro h
      have h2 := pow_lt_pow_left₀ h (vec2Norm_nonneg' p) (by norm_num : 2 ≠ 0)
      rwa [vec2Norm_sq' p] at h2
    · intro h
      nlinarith [vec2Norm_sq' p, vec2Norm_nonneg' p]
  rw [← hpre, ← hhomeo.preimage_frontier, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne']
  ext q
  simp only [Set.mem_preimage, hhomeo_apply, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq,
    toLp_norm_eq_vec2Norm]

/-- Exact Euclidean boundary distance on an open disk of radius `R > 0`:
`distBoundary (disk2 R) p = R - vec2Norm p` for every `p ∈ disk2 R`. -/
lemma distBoundary_disk2 {R : ℝ} (hR : 0 < R) {p : Vec2} (hp : p ∈ disk2 R) :
    distBoundary (disk2 R) p = R - vec2Norm p := by
  have hp_lt : vec2Norm p < R := by
    have hmem : vec2NormSq p < R ^ 2 := hp
    nlinarith [vec2Norm_sq' p, vec2Norm_nonneg' p]
  have hfr_eq : ((WithLp.toLp 2 : Vec2 → EuclideanSpace ℝ (Fin 2)) '' frontier (disk2 R)) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [frontier_disk2 hR]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [toLp_norm_eq_vec2Norm]
    · intro hy
      refine ⟨WithLp.ofLp y, ?_, rfl⟩
      rwa [← toLp_norm_eq_vec2Norm]
  unfold distBoundary
  rw [hfr_eq]
  have hq0_mem : WithLp.toLp 2 ![R, 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    simp only [Metric.mem_sphere, dist_zero_right, toLp_norm_eq_vec2Norm, vec2Norm, vec2NormSq,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    rw [← sq, Real.sqrt_sq hR.le]
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R).Nonempty := ⟨_, hq0_mem⟩
  apply le_antisymm
  · by_cases hp0 : vec2Norm p = 0
    · have hp_zero : p = 0 := eq_zero_of_vec2Norm_eq_zero hp0
      calc Metric.infDist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R)
          ≤ dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![R, 0]) :=
            Metric.infDist_le_dist_of_mem hq0_mem
        _ = R - vec2Norm p := by
            rw [hp0, sub_zero, hp_zero, toLp_dist_eq_vec2Norm]
            unfold vec2Norm vec2NormSq dotProduct
            simp [Fin.sum_univ_two, ← sq, Real.sqrt_sq hR.le]
    · have hp_pos : 0 < vec2Norm p := lt_of_le_of_ne (vec2Norm_nonneg' p) (Ne.symm hp0)
      let q : Vec2 := (R / vec2Norm p) • p
      have hpsq : p 0 * p 0 + p 1 * p 1 = vec2Norm p ^ 2 := by
        rw [vec2Norm_sq' p]; unfold vec2NormSq dotProduct; simp [Fin.sum_univ_two]
      have hq_norm : vec2Norm q = R := by
        have hqsq : vec2NormSq q = R ^ 2 := by
          unfold vec2NormSq dotProduct q
          simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          calc (R / vec2Norm p * p 0) * (R / vec2Norm p * p 0) +
                (R / vec2Norm p * p 1) * (R / vec2Norm p * p 1)
              = (R / vec2Norm p) ^ 2 * (p 0 * p 0 + p 1 * p 1) := by ring
            _ = (R / vec2Norm p) ^ 2 * vec2Norm p ^ 2 := by rw [hpsq]
            _ = R ^ 2 := by field_simp [hp_pos.ne']
        unfold vec2Norm; rw [hqsq, Real.sqrt_sq hR.le]
      have hq_mem : WithLp.toLp 2 q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
        simp only [Metric.mem_sphere, dist_zero_right, toLp_norm_eq_vec2Norm, hq_norm]
      calc Metric.infDist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R)
          ≤ dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 q) :=
            Metric.infDist_le_dist_of_mem hq_mem
        _ = R - vec2Norm p := by
            rw [toLp_dist_eq_vec2Norm]
            have hsub : p - q = ((vec2Norm p - R) / vec2Norm p) • p := by
              ext i; simp only [q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [hp_pos.ne']
            have hdsq : vec2NormSq (p - q) = (R - vec2Norm p) ^ 2 := by
              rw [hsub]
              unfold vec2NormSq dotProduct
              simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
              calc ((vec2Norm p - R) / vec2Norm p * p 0) * ((vec2Norm p - R) / vec2Norm p * p 0) +
                    ((vec2Norm p - R) / vec2Norm p * p 1) * ((vec2Norm p - R) / vec2Norm p * p 1)
                  = ((vec2Norm p - R) / vec2Norm p) ^ 2 * (p 0 * p 0 + p 1 * p 1) := by ring
                _ = ((vec2Norm p - R) / vec2Norm p) ^ 2 * vec2Norm p ^ 2 := by rw [hpsq]
                _ = (R - vec2Norm p) ^ 2 := by field_simp [hp_pos.ne']; ring
            rw [show vec2Norm (p - q) = Real.sqrt (vec2NormSq (p - q)) from rfl,
              hdsq, Real.sqrt_sq (by linarith)]
  · rw [Metric.le_infDist hne]
    intro y hy
    simp only [Metric.mem_sphere, dist_zero_right] at hy
    have htri : dist y 0 ≤ dist y (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) +
        dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2)) 0 := dist_triangle y _ 0
    rw [dist_zero_right, dist_zero_right, dist_comm y, hy, toLp_norm_eq_vec2Norm] at htri
    linarith

lemma disk2_measurableSet (R : ℝ) : MeasurableSet (disk2 R) := by
  have hfn : (fun p : Vec2 => vec2NormSq p) = fun p => p 0 * p 0 + p 1 * p 1 := by
    ext p; simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
  have hmeas_v : Measurable (fun p : Vec2 => vec2NormSq p) := by
    rw [hfn]
    exact ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).add
      ((measurable_pi_apply 1).mul (measurable_pi_apply 1))
  exact measurableSet_lt hmeas_v measurable_const

lemma eikonalCapProj_disk2_subset_zero {R H φ : ℝ} (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H) :
    eikonalCapProj (disk2 R) H φ ⊆ {(0 : Vec2)} := by
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hRle : R ≤ H * Real.tan φ := (div_le_iff₀ htan).mp hdeep
  intro p hp
  rcases hp with ⟨hpD, hpNotRoof⟩
  have hge : H * Real.tan φ ≤ distBoundary (disk2 R) p := by
    by_contra hlt
    push Not at hlt
    exact hpNotRoof ⟨hpD, hlt⟩
  rw [distBoundary_disk2 hR hpD] at hge
  have hp0 : vec2Norm p = 0 := by linarith [vec2Norm_nonneg' p]
  rw [Set.mem_singleton_iff]
  exact eq_zero_of_vec2Norm_eq_zero hp0

lemma volume_eikonalCapProj_disk2 {R H φ : ℝ} (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H) :
    volume (eikonalCapProj (disk2 R) H φ) = 0 :=
  measure_mono_null (eikonalCapProj_disk2_subset_zero hR hφ hdeep) (measure_singleton (0 : Vec2))

lemma volume_real_eikonalRoofProj_disk2 {R H φ : ℝ} (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H) :
    volume.real (eikonalRoofProj (disk2 R) H φ) = Real.pi * R ^ 2 := by
  have hsub : eikonalRoofProj (disk2 R) H φ ⊆ disk2 R := fun _ h => h.1
  have hvol_eq : volume (eikonalRoofProj (disk2 R) H φ) = volume (disk2 R) := by
    apply le_antisymm (measure_mono hsub)
    calc volume (disk2 R)
        ≤ volume (eikonalRoofProj (disk2 R) H φ ∪ eikonalCapProj (disk2 R) H φ) := by
          refine measure_mono fun p hp => ?_
          by_cases h : p ∈ eikonalRoofProj (disk2 R) H φ
          · exact Or.inl h
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (eikonalRoofProj (disk2 R) H φ) + volume (eikonalCapProj (disk2 R) H φ) :=
          measure_union_le _ _
      _ = volume (eikonalRoofProj (disk2 R) H φ) := by
          rw [volume_eikonalCapProj_disk2 hR hφ hdeep, add_zero]
  rw [Measure.real, hvol_eq, volume_disk2 hR.le, ENNReal.toReal_ofReal (by positivity)]

/-- Exact Euclidean eikonal cone volume integral on `disk2 R` when `H ≥ R / tan φ`:
`∫ p in disk2 R, eikonalHeight (disk2 R) H φ p = (1 / 3) π R³ / tan φ`,
proved directly from Mathlib's layer-cake formula and `volume_disk2`. -/
lemma integral_eikonalHeight_disk2 {R H φ : ℝ} (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H) :
    ∫ p in disk2 R, eikonalHeight (disk2 R) H φ p =
      (1 / 3 : ℝ) * Real.pi * R ^ 3 / Real.tan φ := by
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hcongr : ∀ p ∈ disk2 R,
      eikonalHeight (disk2 R) H φ p = (R - vec2Norm p) / Real.tan φ := by
    intro p hp
    unfold eikonalHeight
    rw [distBoundary_disk2 hR hp]
    have hle : (R - vec2Norm p) / Real.tan φ ≤ H := by
      have h1 : (R - vec2Norm p) / Real.tan φ ≤ R / Real.tan φ :=
        div_le_div_of_nonneg_right (by linarith [vec2Norm_nonneg' p]) htan.le
      linarith
    exact min_eq_right hle
  rw [MeasureTheory.setIntegral_congr_fun (disk2_measurableSet R) hcongr,
    MeasureTheory.integral_div]
  congr 1
  have hf_meas : Measurable (fun p : Vec2 => R - vec2Norm p) := by
    have hv : Measurable (fun p : Vec2 => vec2NormSq p) := by
      have hfn : (fun p : Vec2 => vec2NormSq p) = fun p => p 0 * p 0 + p 1 * p 1 := by
        ext p; simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
      rw [hfn]
      exact ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).add
        ((measurable_pi_apply 1).mul (measurable_pi_apply 1))
    exact measurable_const.sub hv.sqrt
  have hf_nn : ∀ᵐ p ∂volume.restrict (disk2 R), 0 ≤ R - vec2Norm p := by
    filter_upwards [ae_restrict_mem (disk2_measurableSet R)] with p hp
    have hmem : vec2NormSq p < R ^ 2 := hp
    nlinarith [vec2Norm_sq' p, vec2Norm_nonneg' p]
  have hf_int : Integrable (fun p : Vec2 => R - vec2Norm p) (volume.restrict (disk2 R)) := by
    have hfin : volume (disk2 R) ≠ ⊤ := by rw [volume_disk2 hR.le]; exact ENNReal.ofReal_ne_top
    refine Integrable.mono' (integrableOn_const (hs := hfin) (C := R))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (disk2_measurableSet R)] with p hp
    have hmem : vec2NormSq p < R ^ 2 := hp
    have h0 : 0 ≤ R - vec2Norm p := by nlinarith [vec2Norm_sq' p, vec2Norm_nonneg' p]
    rw [Real.norm_of_nonneg h0]
    linarith [vec2Norm_nonneg' p]
  rw [hf_int.integral_eq_integral_meas_lt hf_nn]
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      (volume.restrict (disk2 R)).real {p : Vec2 | t < R - vec2Norm p} =
        if t < R then Real.pi * (R - t) ^ 2 else 0 := by
    intro t ht
    rw [Measure.real, Measure.restrict_apply']
    · split_ifs with htR
      · have hset : {p : Vec2 | t < R - vec2Norm p} ∩ disk2 R = disk2 (R - t) := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, disk2]
          have hrnn : 0 ≤ vec2Norm p := vec2Norm_nonneg' p
          have hsq : vec2Norm p ^ 2 = vec2NormSq p := vec2Norm_sq' p
          have hRt : 0 < R - t := sub_pos.mpr htR
          constructor
          · rintro ⟨hlt, _⟩
            have h1 : vec2Norm p < R - t := by linarith
            rw [← hsq]
            exact pow_lt_pow_left₀ h1 hrnn (by norm_num : 2 ≠ 0)
          · intro hlt
            have h1 : vec2Norm p < R - t := by nlinarith
            refine ⟨by linarith, ?_⟩
            rw [← hsq]
            have h2 : vec2Norm p < R := by linarith [Set.mem_Ioi.mp ht]
            exact pow_lt_pow_left₀ h2 hrnn (by norm_num : 2 ≠ 0)
        rw [hset, volume_disk2 (sub_nonneg.mpr htR.le), ENNReal.toReal_ofReal (by positivity)]
      · have hset : {p : Vec2 | t < R - vec2Norm p} ∩ disk2 R = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hlt, _⟩
          linarith [vec2Norm_nonneg' p]
        rw [hset, measure_empty, ENNReal.toReal_zero]
    · exact disk2_measurableSet R
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hslice]
  have hsplit : ∫ t in Ioi (0 : ℝ), (if t < R then Real.pi * (R - t) ^ 2 else 0) =
      ∫ t in Ioo (0 : ℝ) R, Real.pi * (R - t) ^ 2 := by
    have hind : (fun t : ℝ => if t < R then Real.pi * (R - t) ^ 2 else 0) =
        (Iio R).indicator (fun t => Real.pi * (R - t) ^ 2) := by
      ext t; simp [Set.indicator, Set.mem_Iio]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      show Ioi (0 : ℝ) ∩ Iio R = Ioo (0 : ℝ) R by rfl]
  rw [hsplit, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  have hd : ∀ t ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun s : ℝ => -(1 / 3 : ℝ) * Real.pi * (R - s) ^ 3)
        (Real.pi * (R - t) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => R - s) (-1) t := (hasDerivAt_id' t).const_sub R
    have h2 : HasDerivAt (fun s : ℝ => (R - s) ^ 3) (3 * (R - t) ^ 2 * (-1)) t := by
      have hp := h1.pow 3
      convert hp using 1
    convert h2.const_mul (-(1 / 3 : ℝ) * Real.pi) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)) _ _)]
  ring

end GranularArching
