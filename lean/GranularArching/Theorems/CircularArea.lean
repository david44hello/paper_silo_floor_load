-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.LateralArea
public import GranularArching.Theorems.ContinuumLaws

/-! # Surface area of a circular silo

One half-open turn parametrizes the entire circular section of the wall.
Removing the initial point preserves arclength and gives the open interval
used in `circlePerimeterMeasure`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

set_option autoImplicit false

namespace GranularArching

variable {R H : ℝ}

private def circleArc (R s : ℝ) : Vec2 :=
  ![R * Real.cos (s / R), R * Real.sin (s / R)]

private lemma circleArc_injOn (hR : 0 < R) :
    InjOn (circleArc R) (Ico 0 (2 * Real.pi * R)) := by
  intro s hs t ht he
  have hc : Real.cos (s / R) = Real.cos (t / R) :=
    mul_left_cancel₀ hR.ne' (congrFun he 0)
  have hn : Real.sin (s / R) = Real.sin (t / R) :=
    mul_left_cancel₀ hR.ne' (congrFun he 1)
  have hlo : -(2 * Real.pi) < s / R - t / R := by
    linarith [div_nonneg hs.1 hR.le, (div_lt_iff₀ hR).mpr ht.2]
  have hhi : s / R - t / R < 2 * Real.pi := by
    linarith [div_nonneg ht.1 hR.le, (div_lt_iff₀ hR).mpr hs.2]
  apply (div_left_inj₀ hR.ne').mp
  rw [← sub_eq_zero, ← Real.cos_eq_one_iff_of_lt_of_lt hlo hhi, Real.cos_sub, hc, hn]
  simpa only [sq] using Real.cos_sq_add_sin_sq (t / R)

private lemma circleArc_image (hR : 0 < R) :
    circleArc R '' Ico 0 (2 * Real.pi * R) = frontier (disk2 R) := by
  ext p
  rw [mem_frontier_disk2 hR]
  constructor
  · rintro ⟨s, _, rfl⟩
    have he : vec2NormSq (circleArc R s) = R ^ 2 := by
      simp [circleArc, vec2NormSq, dotProduct, Fin.sum_univ_two]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (s / R)
    rw [vec2Norm, he, Real.sqrt_sq hR.le]
  · intro hp
    let z : ℂ := ⟨p 0, p 1⟩
    have hz : ‖z‖ = R := by
      simpa only [Complex.norm_def, Complex.normSq_apply, z, vec2Norm, vec2NormSq,
        dotProduct, Fin.sum_univ_two] using hp
    let θ := toIcoMod Real.two_pi_pos 0 z.arg
    have hθ : θ ∈ Ico 0 (2 * Real.pi) := toIcoMod_mem_Ico' Real.two_pi_pos _
    refine ⟨θ * R, ⟨mul_nonneg hθ.1 hR.le, mul_lt_mul_of_pos_right hθ.2 hR⟩, ?_⟩
    dsimp only [circleArc, θ, toIcoMod]
    rw [mul_div_cancel_right₀ _ hR.ne',
      Real.cos_periodic.sub_zsmul_eq, Real.sin_periodic.sub_zsmul_eq, ← hz,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    ext i
    fin_cases i <;> rfl

private lemma circleArc_lipschitz (hR : 0 < R) : LipschitzWith 1 (circleArc R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul]
  have hb (u v : ℝ) (hu : |u - v| ≤ |s / R - t / R|) :
      dist (R * u) (R * v) ≤ dist s t := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hR]
    refine (mul_le_mul_of_nonneg_left hu hR.le).trans_eq ?_
    rw [← sub_div, abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne']
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  fin_cases i
  · exact hb _ _ (Real.abs_cos_sub_cos_le _ _)
  · exact hb _ _ (Real.abs_sin_sub_sin_le _ _)

private lemma circleArc_unit (hR : 0 < R) (s : ℝ) :
    ∃ v : Vec2, (∀ i, HasDerivAt (fun z => circleArc R z i) (v i) s) ∧
      vec2NormSq v = 1 := by
  refine ⟨![-Real.sin (s / R), Real.cos (s / R)], ?_, ?_⟩
  · have hd := (hasDerivAt_id' s).div_const R
    have hcancel (a : ℝ) : R * (a * (1 / R)) = a := by field_simp
    intro i
    fin_cases i
    · have hc := hd.cos.const_mul R
      rw [hcancel] at hc
      exact hc
    · have hs := hd.sin.const_mul R
      rw [hcancel] at hs
      exact hs
  · simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using Real.sin_sq_add_cos_sq (s / R)

private lemma circleArc_extrusion (hR : 0 < R) (H : ℝ) :
    extrusion (circleArc R) '' parameters (Ico 0 (2 * Real.pi * R)) H =
      siloWall (disk2 R) H := by
  rw [siloWall, ← circleArc_image hR]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hp.2, p 0, hp.1, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨hx, s, hs, he⟩
    refine ⟨![s, x 2], ⟨hs, hx⟩, ?_⟩
    change mkVec3 (circleArc R s) (x 2) = x
    rw [he]
    ext i
    fin_cases i <;> rfl

/-- On the circular wall, Euclidean area is arclength times depth. -/
theorem siloWall_area_disk2 (ha : ParametricArea euclideanArea) (hR : 0 < R) (H : ℝ) :
    euclideanArea.restrict (siloWall (disk2 R) H) =
      siloWallMeasure (circlePerimeterMeasure R) H := by
  rw [← circleArc_extrusion hR, circlePerimeterMeasure, restrict_Ioo_eq_restrict_Ico]
  exact extrusion_area ha measurableSet_Ico (circleArc_injOn hR) (circleArc_lipschitz hR)
    (Eventually.of_forall (circleArc_unit hR)) H

/-- The general area formula gives both caps and the wall of a circular silo. -/
theorem boundaryArea_siloDomain_disk2 (ha : ParametricArea euclideanArea)
    (hR : 0 < R) (hH : 0 < H) :
    boundaryArea (siloDomain (disk2 R) H) =
      siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H :=
  boundaryArea_siloDomain ha.graph (disk_open R) (disk_frontier_null hR) hH
    (siloWall_area_disk2 ha hR H)

/-- Corollary 1.2 with the surface decomposition derived from the area formula. -/
theorem continuum_cohesive_of_parametricArea
    {ρ g φ μw c cw : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (ha : ParametricArea euclideanArea)
    (hR : 0 < R) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hc : 0 ≤ c) (hcw : 0 ≤ cw) (hμ : 0 < μw) (hsub : μw < 1 / Real.tan φ)
    (h : HDivTraction (siloDomain (disk2 R) H) σ (fun _ => (ρ * g) • eZ) t_n)
    (hy : YieldField (siloDomain (disk2 R) H) σ φ c)
    (hWall : CircularWallCoulomb R H μw cw t_n)
    (hM0 : topMoment (disk2 R) t_n = 0) :
    let K := K_plus φ μw
    let α := 2 * (μw / R) * K
    bottomForce (disk2 R) H t_n - (μw / R) * bottomMoment (disk2 R) H t_n ≥
      topSurcharge (disk2 R) t_n * Real.exp (-α * H) +
      ρ * g * (Real.pi * R ^ 2) * expQuot α H -
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) :=
  continuum_cohesive hR hH hφ hc hcw hμ hsub h
    (boundaryArea_siloDomain_disk2 ha hR hH) hy hWall hM0

end GranularArching
