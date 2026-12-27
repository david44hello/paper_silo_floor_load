-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.SiloFloor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Theorem 3: Exact 3D Conical Hopper Screening Law

Proves all four parts of **Theorem 3** (`thm:hopper`):
1. **Undivided Wall-Traction Identity** (`hopper_wall_identity`):
   `μ_h t_r - t_z = (σ_nn sin δ_w - τ_w cos δ_w) / cos(α + δ_w)`, valid even where `σ_nn = 0`.
2. **Hopper Quadratic Roots** (`K_hop_plus_spec`, `K_hop_minus_spec`):
   exact characterization of `K_hop^+` (Eq. `eq:Khop_plus`) and `K_hop^-` (Eq. `eq:Khop_minus`).
3. **Theorem 3(1)** (`theorem_3_1_hopper_lower`): power-law lower bound Eq. `eq:thm3A`.
4. **Theorem 3(2)** (`theorem_3_2_hopper_upper`, `theorem_3_2_cubic_apex_screening`):
   mobilized-slip power-law upper bound Eq. `eq:thm3B` and height-independent `R_1³` cubic
   apex-screening bounds when `m_- > 3`.
5. **Theorem 3(3)** (`theorem_3_3_outlet_eikonal_floor`): outlet eikonal floor Eq. `eq:thm3C`
   and necessary cohesive arch span `R_1 ≤ 3 c / (ρ g)`.
6. **Theorem 3(4)** (`theorem_3_4_cylindrical_limit_roots`, with continuous `α → 0⁺` limit in `HopperLimit.lean`).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-! ## 1. Undivided Wall-Traction Identity -/

/-- **Undivided Conical Hopper Wall-Traction Identity** (Proof Step 1 of Theorem 3):
for `α + δ_w < π/2`, `t_r = σ_nn cos α - τ_w sin α`, `t_z = σ_nn sin α + τ_w cos α`,
and `μ_h = tan(α + δ_w)`,
`μ_h t_r - t_z = (σ_nn sin δ_w - τ_w cos δ_w) / cos(α + δ_w)`. -/
theorem hopper_wall_identity
    {α δw σnn τw : ℝ} (hcos : Real.cos (α + δw) ≠ 0) :
    let tr := σnn * Real.cos α - τw * Real.sin α
    let tz := σnn * Real.sin α + τw * Real.cos α
    muHop α δw * tr - tz = (σnn * Real.sin δw - τw * Real.cos δw) / Real.cos (α + δw) := by
  intro tr tz
  unfold muHop
  rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_sub' hcos]
  congr 1
  dsimp [tr, tz]
  rw [Real.sin_add, Real.cos_add]
  have hsq : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  linear_combination (σnn * Real.sin δw - τw * Real.cos δw) * hsq

lemma hopper_wall_nonneg
    {α δw σnn τw : ℝ} (hsum : 0 ≤ α + δw ∧ α + δw < Real.pi / 2)
    (hfric : τw * Real.cos δw ≤ σnn * Real.sin δw) :
    0 ≤ muHop α δw * (σnn * Real.cos α - τw * Real.sin α) -
      (σnn * Real.sin α + τw * Real.cos α) := by
  have hcos : 0 < Real.cos (α + δw) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsum.2⟩
  rw [hopper_wall_identity hcos.ne']
  exact div_nonneg (by linarith) hcos.le

lemma hopper_wall_eq_zero_mobilized
    {α δw σnn τw : ℝ} (hsum : 0 ≤ α + δw ∧ α + δw < Real.pi / 2)
    (hδ : Real.cos δw ≠ 0) (hmob : τw = Real.tan δw * σnn) :
    muHop α δw * (σnn * Real.cos α - τw * Real.sin α) -
      (σnn * Real.sin α + τw * Real.cos α) = 0 := by
  have hcos : 0 < Real.cos (α + δw) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsum.2⟩
  rw [hopper_wall_identity hcos.ne', hmob, Real.tan_eq_sin_div_cos]
  have hnum : σnn * Real.sin δw - Real.sin δw / Real.cos δw * σnn * Real.cos δw = 0 := by
    field_simp [hδ]; ring
  rw [hnum, zero_div]

/-! ## 2. Exact Hopper Threshold Roots `K_hop^+` and `K_hop^-` -/

/-- Exact specification of `K_hop^+(φ, α, δ_w)` (Theorem 3(1)):
when `μ_h < cot φ`, `K = K_hop^+` satisfies `K > 1 + ½ sin φ`, solves Eq. `eq:Khop_plus`,
and satisfies `∀ |ξ| ≤ μ_h K + ½ tan α, ∀ σ ∈ C_MC(φ, 0), Tr(A(K, ξ) σ) ≤ 0`. -/
theorem K_hop_plus_spec
    {φ α δw : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hsum : 0 < α + δw ∧ α + δw < Real.pi / 2)
    (hμh : muHop α δw < 1 / Real.tan φ) :
    let K := K_hop_plus φ α δw
    1 + Real.sin φ / 2 < K ∧
    (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) * K ^ 2 -
      (2 + Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) * K +
      (1 + Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2) = 0 ∧
    (∀ ξ : ℝ, |ξ| ≤ muHop α δw * K + (1 / 2 : ℝ) * Real.tan α →
      ∀ σ : Mat3, InMohrCoulombZero φ σ → (A_mat K ξ * σ).trace ≤ 0) := by
  intro K
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have htanα := tan_pos_of_mem_Ioo hα
  have hμh_pos : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  set s := Real.sin φ
  set μ := muHop α δw
  set t := Real.tan α
  set a := Real.cos φ ^ 2 - μ ^ 2 * s ^ 2
  set b := 2 + s + s ^ 2 + μ * t * s ^ 2
  set c := 1 + s - (1 / 4 : ℝ) * t ^ 2 * s ^ 2
  have ha_pos : 0 < a := by
    rw [Real.tan_eq_sin_div_cos, one_div_div, lt_div_iff₀ hs] at hμh
    dsimp [a, μ, s]; nlinarith [mul_pos hμh_pos hs]
  have hquad_id : ∀ x : ℝ,
      (x - (1 + s / 2)) ^ 2 - s ^ 2 * ((x + 1 / 2) ^ 2 + (μ * x + t / 2) ^ 2) =
        a * x ^ 2 - b * x + c := fun x => by
    dsimp [a, b, c]; rw [hcsq]; ring
  -- Evaluate quadratic at x₀ = 1 + s/2: strictly negative, hence discriminant > 0 and K > x₀!
  have hq_mid : a * (1 + s / 2) ^ 2 - b * (1 + s / 2) + c < 0 := by
    rw [← hquad_id (1 + s / 2)]
    have h1 : 0 < s ^ 2 * ((1 + s / 2 + 1 / 2) ^ 2 + (μ * (1 + s / 2) + t / 2) ^ 2) := by
      positivity
    linarith
  have hdisc_pos : 0 < b ^ 2 - 4 * a * c := by
    nlinarith [sq_nonneg (2 * a * (1 + s / 2) - b), hq_mid]
  have hK_eq : K = (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := rfl
  have hK_gt : 1 + s / 2 < K := by
    rw [hK_eq, lt_div_iff₀ (by linarith)]
    have h1 : (2 * a * (1 + s / 2) - b) ^ 2 < b ^ 2 - 4 * a * c := by
      nlinarith [hq_mid]
    have hsq := Real.sq_sqrt hdisc_pos.le
    nlinarith [Real.sqrt_pos.mpr hdisc_pos]
  have hK_root : a * K ^ 2 - b * K + c = 0 := by
    have h1 : 2 * a * K - b = Real.sqrt (b ^ 2 - 4 * a * c) := by
      rw [hK_eq]; field_simp [ha_pos.ne']; ring
    have h2 : (2 * a * K - b) ^ 2 = b ^ 2 - 4 * a * c := by
      rw [h1, Real.sq_sqrt hdisc_pos.le]
    have h3 : 4 * a * (a * K ^ 2 - b * K + c) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (by linarith)
  refine ⟨hK_gt, hK_root, ?_⟩
  have hK_pos : 0 < K := by linarith
  have hunsquared : s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2) = K - (1 + s / 2) := by
    have hsq : (s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2)) ^ 2 = (K - (1 + s / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [hquad_id K, hK_root]
    have h1 : 0 ≤ s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2) := by positivity
    have h2 : 0 ≤ K - (1 + s / 2) := by linarith
    nlinarith
  intro ξ hξ
  rw [A_mat_upper_iff hφ hK_pos]
  have hξ_sq : ξ ^ 2 ≤ (μ * K + t / 2) ^ 2 := by
    rw [← sq_abs ξ]
    have hnn : 0 ≤ μ * K + t / 2 := by positivity
    exact pow_le_pow_left₀ (abs_nonneg ξ) (by linarith) 2
  have hle := Real.sqrt_le_sqrt
    (show (K + 1 / 2) ^ 2 + ξ ^ 2 ≤ (K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2 by linarith)
  calc Real.sin φ * Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2)
      ≤ s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hle hs.le
    _ = K - (1 + Real.sin φ / 2) := hunsquared

/-- Exact specification of `K_hop^-(φ, α, δ_w)` (Theorem 3(2)):
whenever `sec α < 2 csc φ - 1` (i.e. `½ sin φ sec α < 1 - ½ sin φ`), `K = K_hop^-`
satisfies `0 < K < 1 - ½ sin φ`, solves Eq. `eq:Khop_minus`, and satisfies
`∀ |ξ| ≤ μ_h K + ½ tan α, ∀ σ ∈ C_MC(φ, 0), 0 ≤ Tr(A(K, ξ) σ)`. -/
theorem K_hop_minus_spec
    {φ α δw : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hsum : 0 < α + δw ∧ α + δw < Real.pi / 2)
    (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1) :
    let K := K_hop_minus φ α δw
    0 < K ∧ K < 1 - Real.sin φ / 2 ∧
    (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) * K ^ 2 -
      (2 - Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) * K +
      (1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2) = 0 ∧
    (∀ ξ : ℝ, |ξ| ≤ muHop α δw * K + (1 / 2 : ℝ) * Real.tan α →
      ∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A_mat K ξ * σ).trace) := by
  intro K
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hcα := cos_pos_of_mem_Ioo hα
  have htanα := tan_pos_of_mem_Ioo hα
  have hμh_pos : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  set s := Real.sin φ
  set μ := muHop α δw
  set t := Real.tan α
  set a := Real.cos φ ^ 2 - μ ^ 2 * s ^ 2
  set b := 2 - s + s ^ 2 + μ * t * s ^ 2
  set c := 1 - s - (1 / 4 : ℝ) * t ^ 2 * s ^ 2
  have hc_pos : 0 < c := by
    have h1 : s / Real.cos α < 2 - s := by
      have h2 := mul_lt_mul_of_pos_left hsec hs
      have h3 : s * (2 / s - 1) = 2 - s := by field_simp [hs.ne']
      rw [mul_one_div, h3] at h2; exact h2
    have hsec_sq : (1 / Real.cos α) ^ 2 = 1 + t ^ 2 := by
      dsimp [t]; rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, one_pow]
      have hsqα : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      field_simp [hcα.ne']; linarith
    have hsq : s ^ 2 * (1 + t ^ 2) < (2 - s) ^ 2 := by
      have h2 : (s / Real.cos α) ^ 2 < (2 - s) ^ 2 := by
        nlinarith only [h1, div_pos hs hcα, hs1]
      have h3 : (s / Real.cos α) ^ 2 = s ^ 2 * (1 / Real.cos α) ^ 2 := by ring
      rw [h3, hsec_sq] at h2; exact h2
    dsimp [c]; nlinarith only [hsq]
  have hb_pos : 0 < b := by dsimp [b]; nlinarith only [hs, hs1, sq_nonneg s, mul_pos hμh_pos htanα]
  have hquad_id : ∀ x : ℝ,
      ((1 - s / 2) - x) ^ 2 - s ^ 2 * ((x + 1 / 2) ^ 2 + (μ * x + t / 2) ^ 2) =
        a * x ^ 2 - b * x + c := fun x => by
    dsimp [a, b, c]; rw [hcsq]; ring
  have hq_mid : a * (1 - s / 2) ^ 2 - b * (1 - s / 2) + c < 0 := by
    rw [← hquad_id (1 - s / 2)]
    have h1 : 0 < s ^ 2 * ((1 - s / 2 + 1 / 2) ^ 2 + (μ * (1 - s / 2) + t / 2) ^ 2) :=
      mul_pos (sq_pos_of_pos hs) (by nlinarith only [hs1, sq_nonneg (μ * (1 - s / 2) + t / 2)])
    linarith
  have hdisc_pos : 0 < b ^ 2 - 4 * a * c := by
    by_cases ha0 : a ≤ 0
    · nlinarith only [sq_pos_of_pos hb_pos, ha0, hc_pos]
    · push Not at ha0
      have hid : b ^ 2 - 4 * a * c = (2 * a * (1 - s / 2) - b) ^ 2 -
          4 * a * (a * (1 - s / 2) ^ 2 - b * (1 - s / 2) + c) := by ring
      nlinarith only [hid, sq_nonneg (2 * a * (1 - s / 2) - b), ha0, hq_mid]
  set Rdisc : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
  have hRdisc_pos : 0 < Rdisc := Real.sqrt_pos.mpr hdisc_pos
  have hRdisc_sq : Rdisc ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc_pos.le
  let den := b + Rdisc
  have hden_pos : 0 < den := by dsimp [den]; linarith
  have hK_eq : K = 2 * c / den := rfl
  have hK_pos : 0 < K := by rw [hK_eq]; exact div_pos (by linarith) hden_pos
  have hden_sq : den * (den - 2 * b) = -4 * a * c := by
    have h1 : den * (den - 2 * b) = Rdisc ^ 2 - b ^ 2 := by dsimp [den]; ring
    linear_combination h1 + hRdisc_sq
  have hdenK : den * K = 2 * c := by rw [hK_eq]; field_simp [hden_pos.ne']
  have hK_root : a * K ^ 2 - b * K + c = 0 := by
    have hprod : (a * K ^ 2 - b * K + c) * den = 0 := by
      linear_combination (K / 2) * hden_sq - (den / 2 - a * K) * hdenK
    exact (mul_eq_zero.mp hprod).resolve_right hden_pos.ne'
  -- Prove K < 1 - s/2 using q(0) = c > 0, q(1 - s/2) < 0, and q(K) = 0
  have hK_lt : K < 1 - s / 2 := by
    let x₀ := 1 - s / 2
    have hq_mid' : a * x₀ ^ 2 - b * x₀ + c < 0 := hq_mid
    have hfac : (a * x₀ ^ 2 - b * x₀ + c) * den = (2 * c - den * x₀) * (den / 2 - a * x₀) := by
      linear_combination (x₀ / 2) * hden_sq
    have hother_pos : 0 < den / 2 - a * x₀ := by
      by_cases ha0 : a ≤ 0
      · have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
        nlinarith only [hden_pos, ha0, hx₀_pos]
      · push Not at ha0
        have hid : (2 * a * x₀ - b) ^ 2 - Rdisc ^ 2 = 4 * a * (a * x₀ ^ 2 - b * x₀ + c) := by
          linear_combination -hRdisc_sq
        have h1 : (2 * a * x₀ - b) ^ 2 < Rdisc ^ 2 := by nlinarith only [hid, ha0, hq_mid']
        have h2 : 2 * a * x₀ - b < Rdisc := by nlinarith only [h1, hRdisc_pos]
        dsimp [den]; linarith
    have hneg_prod : (2 * c - den * x₀) * (den / 2 - a * x₀) < 0 := by
      rw [← hfac]; exact mul_neg_of_neg_of_pos hq_mid' hden_pos
    have h2c_lt : 2 * c < den * x₀ := by nlinarith only [hneg_prod, hother_pos]
    dsimp [x₀] at h2c_lt
    rw [hK_eq, div_lt_iff₀ hden_pos]; linarith
  refine ⟨hK_pos, hK_lt, hK_root, ?_⟩
  have hunsquared : s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2) = (1 - s / 2) - K := by
    have hsq : (s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2)) ^ 2 = ((1 - s / 2) - K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [hquad_id K, hK_root]
    have h1 : 0 ≤ s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2) := by positivity
    have h2 : 0 ≤ (1 - s / 2) - K := by linarith
    nlinarith
  intro ξ hξ
  rw [A_mat_lower_iff hφ hK_pos]
  have hξ_sq : ξ ^ 2 ≤ (μ * K + t / 2) ^ 2 := by
    rw [← sq_abs ξ]
    have hnn : 0 ≤ μ * K + t / 2 := by positivity
    exact pow_le_pow_left₀ (abs_nonneg ξ) (by linarith) 2
  have hle := Real.sqrt_le_sqrt
    (show (K + 1 / 2) ^ 2 + ξ ^ 2 ≤ (K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2 by linarith)
  calc Real.sin φ * Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2)
      ≤ s * Real.sqrt ((K + 1 / 2) ^ 2 + (μ * K + t / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hle hs.le
    _ = (1 - Real.sin φ / 2) - K := hunsquared

/-! ## 3. Hopper Power-Law Test Fields and Gradients -/

lemma contDiffOn_hopper_eZ (Z0 m : ℝ) :
    ContDiffOn ℝ 1 (fun y : Vec3 => (Z0 - y 2) ^ (-m) • eZ) {y : Vec3 | y 2 < Z0} := by
  have hsub : ContDiffOn ℝ 1 (fun y : Vec3 => Z0 - y 2) {y : Vec3 | y 2 < Z0} :=
    (contDiff_const.sub (contDiff_coord 2)).contDiffOn
  have hpow : ContDiffOn ℝ 1 (fun y : Vec3 => (Z0 - y 2) ^ (-m)) {y : Vec3 | y 2 < Z0} :=
    hsub.rpow_const_of_ne (fun y hy => sub_ne_zero.mpr (ne_of_gt hy))
  exact hpow.smul contDiffOn_const

lemma frobInner_gradVec_hopper_eZ {Z0 m : ℝ} {x : Vec3} (hx : x 2 < Z0) (σ : Mat3) :
    frobInner (gradVec (fun y => (Z0 - y 2) ^ (-m) • eZ) x) σ =
      m * (Z0 - x 2) ^ (-(m + 1)) * σ 2 2 := by
  have hs_pos : 0 < Z0 - x 2 := sub_pos.mpr hx
  have hd0 : (fun y : Vec3 => ((Z0 - y 2) ^ (-m) • eZ) 0) = fun _ => 0 := by ext y; simp [eZ]
  have hd1 : (fun y : Vec3 => ((Z0 - y 2) ^ (-m) • eZ) 1) = fun _ => 0 := by ext y; simp [eZ]
  have hd2 : HasFDerivAt (fun y : Vec3 => ((Z0 - y 2) ^ (-m) • eZ) 2)
      ((m * (Z0 - x 2) ^ (-(m + 1))) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => ((Z0 - y 2) ^ (-m) • eZ) 2) = fun y => (Z0 - y 2) ^ (-m) := by
      ext y; simp [eZ]
    rw [hfn]
    have hsub : HasFDerivAt (fun y : Vec3 => Z0 - y 2)
        ((-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
      convert (hasFDerivAt_const Z0 x).sub (hasFDerivAt_coord 2 x) using 1
      ext v; simp
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-m)) ((-m) * (Z0 - x 2) ^ (-m - 1)) (Z0 - x 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hcomp := hpow.comp_hasFDerivAt x hsub
    have hder : ((-m) * (Z0 - x 2) ^ (-m - 1)) • ((-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)) =
        (m * (Z0 - x 2) ^ (-(m + 1))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3) := by
      ext v; simp [show -m - 1 = -(m + 1) by ring]
    rw [hder] at hcomp
    exact hcomp
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0, hd1, hd2.fderiv]
  simp

lemma contDiffOn_hopper_horiz (Z0 c m : ℝ) :
    ContDiffOn ℝ 1 (fun y : Vec3 => (c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y))
      {y : Vec3 | y 2 < Z0} := by
  have hsub : ContDiffOn ℝ 1 (fun y : Vec3 => Z0 - y 2) {y : Vec3 | y 2 < Z0} :=
    (contDiff_const.sub (contDiff_coord 2)).contDiffOn
  have hpow : ContDiffOn ℝ 1 (fun y : Vec3 => c * (Z0 - y 2) ^ (-(m + 1))) {y : Vec3 | y 2 < Z0} :=
    contDiffOn_const.mul (hsub.rpow_const_of_ne (fun y hy => sub_ne_zero.mpr (ne_of_gt hy)))
  exact hpow.smul contDiff_horizVec3.contDiffOn

lemma frobInner_gradVec_hopper_horiz {Z0 c m : ℝ} {x : Vec3} (hx : x 2 < Z0) (σ : Mat3) :
    frobInner (gradVec (fun y => (c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y)) x) σ =
      c * (Z0 - x 2) ^ (-(m + 1)) *
        (σ 0 0 + σ 1 1 + ((m + 1) / (Z0 - x 2)) * dotProduct (horiz x) (horizShear σ)) := by
  have hs_pos : 0 < Z0 - x 2 := sub_pos.mpr hx
  have hP : HasFDerivAt (fun y : Vec3 => c * (Z0 - y 2) ^ (-(m + 1)))
      ((c * (m + 1) * (Z0 - x 2) ^ (-(m + 1) - 1)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hsub : HasFDerivAt (fun y : Vec3 => Z0 - y 2)
        ((-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
      convert (hasFDerivAt_const Z0 x).sub (hasFDerivAt_coord 2 x) using 1
      ext v; simp
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-(m + 1)))
        ((-(m + 1)) * (Z0 - x 2) ^ (-(m + 1) - 1)) (Z0 - x 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hcomp := (hpow.comp_hasFDerivAt x hsub).const_mul c
    have hder : c • ((-(m + 1) * (Z0 - x 2) ^ (-(m + 1) - 1)) •
        ((-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3))) =
        (c * (m + 1) * (Z0 - x 2) ^ (-(m + 1) - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3) := by
      ext v; simp; ring
    rw [hder] at hcomp
    exact hcomp
  have hd0 : HasFDerivAt (fun y : Vec3 => ((c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y)) 0)
      ((c * (Z0 - x 2) ^ (-(m + 1))) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        (x 0 * (c * (m + 1) * (Z0 - x 2) ^ (-(m + 1) - 1))) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => ((c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y)) 0) =
        fun y => (c * (Z0 - y 2) ^ (-(m + 1))) * y 0 := by ext y; simp [horizVec3, horiz]
    rw [hfn]
    convert hP.mul (hasFDerivAt_coord 0 x) using 1
    ext v; simp; ring
  have hd1 : HasFDerivAt (fun y : Vec3 => ((c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y)) 1)
      ((c * (Z0 - x 2) ^ (-(m + 1))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        (x 1 * (c * (m + 1) * (Z0 - x 2) ^ (-(m + 1) - 1))) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => ((c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y)) 1) =
        fun y => (c * (Z0 - y 2) ^ (-(m + 1))) * y 1 := by ext y; simp [horizVec3, horiz]
    rw [hfn]
    convert hP.mul (hasFDerivAt_coord 1 x) using 1
    ext v; simp; ring
  have hd2 : (fun y : Vec3 => ((c * (Z0 - y 2) ^ (-(m + 1))) • horizVec3 (horiz y)) 2) = fun _ => 0 := by
    ext y; simp [horizVec3, horiz]
  have hrpow_div : (Z0 - x 2) ^ (-(m + 1) - 1) = (Z0 - x 2) ^ (-(m + 1)) / (Z0 - x 2) := by
    rw [show -(m + 1) - 1 = -(m + 1) + (-1) by ring, Real.rpow_add hs_pos, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrpow_div] at hd0 hd1
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0.fderiv, hd1.fderiv, hd2]
  simp [dotProduct, horiz, horizShear, Fin.sum_univ_two]
  ring

/-! ## 4. Theorem 3(1) & 3(2): Power-Law Hopper Bounds & Cubic Apex Screening -/

/-- **Theorem 3(1) (Power-Law Conical Hopper Lower Bound, Eq. `eq:thm3A`).**
Tests global weak `H(div)` Gauss--Green on the converging circular hopper `Ω` against
`v₁(x) = (Z₀ - z)^{-m_+} e_z` and `v₂(x) = (μ_h / tan α) (Z₀ - z)^{-(m_+ + 1)} (x_⊥, 0)`,
combining `hopper_wall_nonneg`, `K_hop_plus_spec`, and `horiz_virial_le_zero`. -/
theorem theorem_3_1_hopper_lower
    {Z0 H ρ g φ α δw : ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hsum : 0 < α + δw ∧ α + δw < Real.pi / 2)
    (hμh : muHop α δw < 1 / Real.tan φ)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ x ∂μWall,
      x 2 < Z0 ∧
      vec2Norm (horiz x) = hopperRadius Z0 α (x 2) ∧
      ∃ σnn τw : ℝ,
        dotProduct (horiz x) (horiz (t_n x)) = hopperRadius Z0 α (x 2) * (σnn * Real.cos α - τw * Real.sin α) ∧
        t_n x 2 = σnn * Real.sin α + τw * Real.cos α ∧
        τw * Real.cos δw ≤ σnn * Real.sin δw)
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hInt1_div : IntegrableOn (fun x => dotProduct ((Z0 - x 2) ^ (-mHopPlus φ α δw) • eZ) ((ρ * g) • eZ)) (hopperDomain Z0 H α) volume)
    (hInt1_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => (Z0 - y 2) ^ (-mHopPlus φ α δw) • eZ) x) (σ x)) (hopperDomain Z0 H α) volume)
    (hInt1_bdy : Integrable (fun x => dotProduct ((Z0 - x 2) ^ (-mHopPlus φ α δw) • eZ) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) + siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall))
    (hInt2_div : IntegrableOn (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopPlus φ α δw + 1))) • horizVec3 (horiz x)) ((ρ * g) • eZ)) (hopperDomain Z0 H α) volume)
    (hInt2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mHopPlus φ α δw + 1))) • horizVec3 (horiz y)) x) (σ x)) (hopperDomain Z0 H α) volume)
    (hInt2_bdy : Integrable (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopPlus φ α δw + 1))) • horizVec3 (horiz x)) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) + siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let mp := mHopPlus φ α δw
    bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n ≥
      (R1 / R0) ^ mp * topSurcharge (disk2 R0) t_n +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mp (R1 / R0) := by
  intro R0 R1 mp
  set s0 := Z0
  set s1 := Z0 - H
  have hs1_pos : 0 < s1 := sub_pos.mpr hHZ
  have hs0_pos : 0 < s0 := by linarith
  have htanα := tan_pos_of_mem_Ioo hα
  have hμh_pos : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hR1_pos : 0 < R1 := mul_pos hs1_pos htanα
  have hR0_pos : 0 < R0 := by dsimp [R0, hopperRadius]; rw [sub_zero]; exact mul_pos hs0_pos htanα
  set U : Set Vec3 := {y : Vec3 | y 2 < Z0}
  have hU_open : IsOpen U := isOpen_lt (continuous_apply 2) continuous_const
  have hclos : closure (hopperDomain Z0 H α) ⊆ U := by
    have hsub : hopperDomain Z0 H α ⊆ {y : Vec3 | y 2 ≤ H} := fun y hy => hy.2.1.le
    have hcl : closure (hopperDomain Z0 H α) ⊆ {y : Vec3 | y 2 ≤ H} :=
      closure_minimal hsub (isClosed_le (continuous_apply 2) continuous_const)
    intro y hy; exact lt_of_le_of_lt (hcl hy) hHZ
  have hGG1 := hGG U (fun y => (Z0 - y 2) ^ (-mp) • eZ) hU_open hclos
    (contDiffOn_hopper_eZ Z0 mp) hInt1_div hInt1_grad hInt1_bdy
  have hGG2 := hGG U (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mp + 1))) • horizVec3 (horiz y))
    hU_open hclos (contDiffOn_hopper_horiz Z0 (muHop α δw / Real.tan α) mp)
    hInt2_div hInt2_grad hInt2_bdy
  -- Evaluate body-force terms
  have hdiv1 : (∫ x in hopperDomain Z0 H α, dotProduct ((Z0 - x 2) ^ (-mp) • eZ) ((ρ * g) • eZ)) =
      s1 ^ (-mp) * (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mp (R1 / R0) := by
    have hfn : (fun x : Vec3 => dotProduct ((Z0 - x 2) ^ (-mp) • eZ) ((ρ * g) • eZ)) =
        fun x => (ρ * g) * (Z0 - x 2) ^ (-mp) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, integral_const_mul, integral_hopperDomain_rpow hH hHZ hα mp]; ring
  have hdiv2 : (∫ x in hopperDomain Z0 H α,
      dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1))) • horizVec3 (horiz x)) ((ρ * g) • eZ)) = 0 := by
    have hfn : (fun x : Vec3 =>
        dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1))) • horizVec3 (horiz x)) ((ρ * g) • eZ)) =
        fun _ => 0 := by ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
    rw [hfn, integral_zero]
  -- Split boundary integrals
  have h12_1 := hInt1_bdy.left_of_add_measure
  have h3_1 := hInt1_bdy.right_of_add_measure
  have h1_1 := h12_1.left_of_add_measure
  have h2_1 := h12_1.right_of_add_measure
  rw [integral_add_measure h12_1 h3_1, integral_add_measure h1_1 h2_1] at hGG1
  have h12_2 := hInt2_bdy.left_of_add_measure
  have h3_2 := hInt2_bdy.right_of_add_measure
  have h1_2 := h12_2.left_of_add_measure
  have h2_2 := h12_2.right_of_add_measure
  rw [integral_add_measure h12_2 h3_2, integral_add_measure h1_2 h2_2] at hGG2
  have hb1_top : (∫ x, dotProduct ((Z0 - x 2) ^ (-mp) • eZ) (t_n x) ∂siloTopMeasure (disk2 R0)) =
      -(s0 ^ (-mp) * topSurcharge (disk2 R0) t_n) := by
    unfold siloTopMeasure at h1_1 ⊢
    unfold topSurcharge
    rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1_1.aestronglyMeasurable,
      ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three, s0, mp]
  have hb1_bot : (∫ x, dotProduct ((Z0 - x 2) ^ (-mp) • eZ) (t_n x) ∂siloBotMeasure (disk2 R1) H) =
      s1 ^ (-mp) * bottomForce (disk2 R1) H t_n := by
    unfold siloBotMeasure at h2_1 ⊢
    unfold bottomForce
    rw [integral_map (measurable_mkVec3_const H).aemeasurable h2_1.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three, s0, s1, mp]
  have hb2_top : (∫ x, dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1))) • horizVec3 (horiz x)) (t_n x) ∂siloTopMeasure (disk2 R0)) = 0 := by
    unfold siloTopMeasure at h1_2 ⊢
    rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1_2.aestronglyMeasurable]
    have hrew : (∫ p in disk2 R0, dotProduct (((muHop α δw / Real.tan α) * (Z0 - mkVec3 p 0 2) ^ (-(mp + 1))) • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
        -((muHop α δw / Real.tan α) * s0 ^ (-(mp + 1))) * topMoment (disk2 R0) t_n := by
      unfold topMoment; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, s0]; ring
    rw [hrew, hM0, mul_zero]
  have hb2_bot : (∫ x, dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1))) • horizVec3 (horiz x)) (t_n x) ∂siloBotMeasure (disk2 R1) H) =
      s1 ^ (-mp) * (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n := by
    unfold siloBotMeasure at h2_2 ⊢
    unfold bottomMoment
    rw [integral_map (measurable_mkVec3_const H).aemeasurable h2_2.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hpow : s1 ^ (-(mp + 1)) = s1 ^ (-mp) / s1 := by
      rw [show -(mp + 1) = -mp + (-1) by ring, Real.rpow_add hs1_pos, Real.rpow_neg_one, div_eq_mul_inv]
    have hcoef : muHop α δw / Real.tan α * s1 ^ (-(mp + 1)) = s1 ^ (-mp) * (muHop α δw / R1) := by
      rw [hpow]; dsimp [R1, hopperRadius, s1]; field_simp [htanα.ne', hs1_pos.ne']
    simp only [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    have hs1eq : Z0 - H = s1 := rfl
    rw [hs1eq]
    linear_combination (p 0 * t_n ![p 0, p 1, H] 0 + p 1 * t_n ![p 0, p 1, H] 1) * hcoef
  -- Wall integral: ∫_wall v₁ · t_n ≤ ∫_wall v₂ · t_n via hopper_wall_nonneg
  have hwall_le :
      (∫ x, dotProduct ((Z0 - x 2) ^ (-mp) • eZ) (t_n x) ∂μWall) ≤
      ∫ x, dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1))) • horizVec3 (horiz x)) (t_n x) ∂μWall := by
    refine integral_mono_ae h3_1 h3_2 ?_
    filter_upwards [hWall] with x ⟨hxZ, _, σnn, τw, htr, htz, hfric⟩
    have hsz : 0 < Z0 - x 2 := sub_pos.mpr hxZ
    have hpow : (Z0 - x 2) ^ (-(mp + 1)) = (Z0 - x 2) ^ (-mp) / (Z0 - x 2) := by
      rw [show -(mp + 1) = -mp + (-1) by ring, Real.rpow_add hsz, Real.rpow_neg_one, div_eq_mul_inv]
    have h1 : dotProduct ((Z0 - x 2) ^ (-mp) • eZ) (t_n x) =
        (Z0 - x 2) ^ (-mp) * (σnn * Real.sin α + τw * Real.cos α) := by
      simp [eZ, dotProduct, Fin.sum_univ_three, htz]
    have h2 : dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1))) • horizVec3 (horiz x)) (t_n x) =
        (Z0 - x 2) ^ (-mp) * (muHop α δw * (σnn * Real.cos α - τw * Real.sin α)) := by
      have hdot : dotProduct (horizVec3 (horiz x)) (t_n x) = dotProduct (horiz x) (horiz (t_n x)) := by
        simp [horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [smul_dotProduct, smul_eq_mul, hdot, htr, hpow]
      unfold hopperRadius
      field_simp [htanα.ne', hsz.ne']
      ring
    rw [h1, h2]
    have hnn := hopper_wall_nonneg ⟨hsum.1.le, hsum.2⟩ hfric
    have hwpos : 0 < (Z0 - x 2) ^ (-mp) := Real.rpow_pos_of_pos hsz _
    nlinarith
  -- Volume integral: ∫_Ω grad v₂ : σ ≤ ∫_Ω grad v₁ : σ via K_hop_plus_spec + horiz_virial_le_zero
  have hvol_le :
      (∫ x in hopperDomain Z0 H α,
        frobInner (gradVec (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mp + 1))) • horizVec3 (horiz y)) x) (σ x)) ≤
      ∫ x in hopperDomain Z0 H α,
        frobInner (gradVec (fun y => (Z0 - y 2) ^ (-mp) • eZ) x) (σ x) := by
    refine setIntegral_mono_ae_restrict hInt2_grad hInt1_grad ?_
    have hhop_meas : MeasurableSet (hopperDomain Z0 H α) := by
      have h1 : Measurable (fun x : Vec3 => vec2NormSq (horiz x)) := by
        have hfn : (fun x : Vec3 => vec2NormSq (horiz x)) = fun x => x 0 * x 0 + x 1 * x 1 := by
          ext x; simp [vec2NormSq, dotProduct, horiz, Fin.sum_univ_two]
        rw [hfn]
        exact ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).add
          ((measurable_pi_apply 1).mul (measurable_pi_apply 1))
      have h2 : Measurable (fun x : Vec3 => (hopperRadius Z0 α (x 2)) ^ 2) :=
        ((measurable_const.sub (measurable_pi_apply 2)).mul measurable_const).pow_const 2
      exact (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
        ((measurableSet_lt (measurable_pi_apply 2) measurable_const).inter (measurableSet_lt h1 h2))
    filter_upwards [ae_restrict_mem hhop_meas, hMC] with x hx hσx
    have hxZ : x 2 < Z0 := lt_trans hx.2.1 hHZ
    have hsz : 0 < Z0 - x 2 := sub_pos.mpr hxZ
    rw [frobInner_gradVec_hopper_horiz hxZ, frobInner_gradVec_hopper_eZ hxZ]
    set Kp := K_hop_plus φ α δw
    obtain ⟨hKp_gt, _, hA⟩ := K_hop_plus_spec hφ hα hsum hμh
    have hr_le : vec2Norm (horiz x) ≤ hopperRadius Z0 α (x 2) := by
      unfold vec2Norm
      have h1 : vec2NormSq (horiz x) ≤ (hopperRadius Z0 α (x 2)) ^ 2 := hx.2.2.le
      calc Real.sqrt (vec2NormSq (horiz x))
          ≤ Real.sqrt ((hopperRadius Z0 α (x 2)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = hopperRadius Z0 α (x 2) := Real.sqrt_sq (mul_pos hsz htanα).le
    have hα0_bd : |(mp + 1) / (2 * (Z0 - x 2))| * vec2Norm (horiz x) ≤
        muHop α δw * Kp + (1 / 2 : ℝ) * Real.tan α := by
      have hmp_pos : 0 < mp := by
        dsimp [mp, mHopPlus]; have : 0 < Kp := by linarith [sin_pos_of_mem_Ioo hφ]
        positivity
      rw [abs_of_nonneg (by positivity)]
      calc (mp + 1) / (2 * (Z0 - x 2)) * vec2Norm (horiz x)
          ≤ (mp + 1) / (2 * (Z0 - x 2)) * ((Z0 - x 2) * Real.tan α) :=
            mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = (mp + 1) * Real.tan α / 2 := by field_simp [hsz.ne']
        _ = muHop α δw * Kp + (1 / 2 : ℝ) * Real.tan α := by
            dsimp [mp, mHopPlus, Kp]; field_simp [htanα.ne']
    have hpt := horiz_virial_le_zero hφ hA hσx hα0_bd
    have hrew :
        (muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1)) *
          (σ x 0 0 + σ x 1 1 + ((mp + 1) / (Z0 - x 2)) * dotProduct (horiz x) (horizShear (σ x))) -
        mp * (Z0 - x 2) ^ (-(mp + 1)) * σ x 2 2 =
        (muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1)) *
          (σ x 0 0 + σ x 1 1 + 2 * ((mp + 1) / (2 * (Z0 - x 2))) * dotProduct (horiz x) (horizShear (σ x)) -
            2 * Kp * σ x 2 2) := by
      dsimp [mp, mHopPlus, Kp]; field_simp [htanα.ne', hμh_pos.ne', hsz.ne']
    have hnonpos : (muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mp + 1)) *
        (σ x 0 0 + σ x 1 1 + 2 * ((mp + 1) / (2 * (Z0 - x 2))) * dotProduct (horiz x) (horizShear (σ x)) -
          2 * Kp * σ x 2 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg hμh_pos.le htanα.le) (Real.rpow_pos_of_pos hsz _).le) hpt
    linarith
  rw [hdiv1, hb1_top, hb1_bot] at hGG1
  rw [hdiv2, hb2_top, hb2_bot, zero_add] at hGG2
  have hcomb :
      s1 ^ (-mp) * (bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n) ≥
        s0 ^ (-mp) * topSurcharge (disk2 R0) t_n +
        s1 ^ (-mp) * (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mp (R1 / R0) := by
    linarith
  have hs1p_pos : 0 < s1 ^ mp := Real.rpow_pos_of_pos hs1_pos mp
  have hmul := mul_le_mul_of_nonneg_left hcomb hs1p_pos.le
  have hcancel : s1 ^ mp * (s1 ^ (-mp)) = 1 := by
    rw [← Real.rpow_add hs1_pos, add_neg_cancel, Real.rpow_zero]
  have hratio : s1 ^ mp * s0 ^ (-mp) = (R1 / R0) ^ mp := by
    have hRrat : R1 / R0 = s1 / s0 := by
      dsimp [R1, R0, hopperRadius, s1, s0]; field_simp [htanα.ne']; ring
    rw [hRrat, Real.div_rpow hs1_pos.le hs0_pos.le, Real.rpow_neg hs0_pos.le, div_eq_mul_inv]
  have hL : s1 ^ mp * (s1 ^ (-mp) * (bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n)) =
      bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n := by
    rw [← mul_assoc, hcancel, one_mul]
  have hR_eq : s1 ^ mp * (s0 ^ (-mp) * topSurcharge (disk2 R0) t_n +
      s1 ^ (-mp) * (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mp (R1 / R0)) =
      (R1 / R0) ^ mp * topSurcharge (disk2 R0) t_n +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mp (R1 / R0) := by
    rw [mul_add, ← mul_assoc, hratio, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  rw [hL, hR_eq] at hmul
  exact hmul

/-- **Theorem 3(2) (Mobilized-Slip Conical Hopper Power-Law Upper Bound, Eq. `eq:thm3B`).**
Dual of Theorem 3(1) using `hopper_wall_eq_zero_mobilized`, `K_hop_minus_spec`, and
`horiz_virial_ge_zero`. -/
theorem theorem_3_2_hopper_upper
    {Z0 H ρ g φ α δw : ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hsum : 0 < α + δw ∧ α + δw < Real.pi / 2)
    (hδcos : Real.cos δw ≠ 0)
    (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ x ∂μWall,
      x 2 < Z0 ∧
      vec2Norm (horiz x) = hopperRadius Z0 α (x 2) ∧
      ∃ σnn τw : ℝ,
        dotProduct (horiz x) (horiz (t_n x)) = hopperRadius Z0 α (x 2) * (σnn * Real.cos α - τw * Real.sin α) ∧
        t_n x 2 = σnn * Real.sin α + τw * Real.cos α ∧
        τw = Real.tan δw * σnn)
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hInt1_div : IntegrableOn (fun x => dotProduct ((Z0 - x 2) ^ (-mHopMinus φ α δw) • eZ) ((ρ * g) • eZ)) (hopperDomain Z0 H α) volume)
    (hInt1_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => (Z0 - y 2) ^ (-mHopMinus φ α δw) • eZ) x) (σ x)) (hopperDomain Z0 H α) volume)
    (hInt1_bdy : Integrable (fun x => dotProduct ((Z0 - x 2) ^ (-mHopMinus φ α δw) • eZ) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) + siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall))
    (hInt2_div : IntegrableOn (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopMinus φ α δw + 1))) • horizVec3 (horiz x)) ((ρ * g) • eZ)) (hopperDomain Z0 H α) volume)
    (hInt2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mHopMinus φ α δw + 1))) • horizVec3 (horiz y)) x) (σ x)) (hopperDomain Z0 H α) volume)
    (hInt2_bdy : Integrable (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopMinus φ α δw + 1))) • horizVec3 (horiz x)) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) + siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let mm := mHopMinus φ α δw
    bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n ≤
      (R1 / R0) ^ mm * topSurcharge (disk2 R0) t_n +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mm (R1 / R0) := by
  intro R0 R1 mm
  set s0 := Z0
  set s1 := Z0 - H
  have hs1_pos : 0 < s1 := sub_pos.mpr hHZ
  have hs0_pos : 0 < s0 := by linarith
  have htanα := tan_pos_of_mem_Ioo hα
  have hμh_pos : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  set U : Set Vec3 := {y : Vec3 | y 2 < Z0}
  have hU_open : IsOpen U := isOpen_lt (continuous_apply 2) continuous_const
  have hclos : closure (hopperDomain Z0 H α) ⊆ U := by
    have hsub : hopperDomain Z0 H α ⊆ {y : Vec3 | y 2 ≤ H} := fun y hy => hy.2.1.le
    have hcl : closure (hopperDomain Z0 H α) ⊆ {y : Vec3 | y 2 ≤ H} :=
      closure_minimal hsub (isClosed_le (continuous_apply 2) continuous_const)
    intro y hy; exact lt_of_le_of_lt (hcl hy) hHZ
  have hGG1 := hGG U (fun y => (Z0 - y 2) ^ (-mm) • eZ) hU_open hclos
    (contDiffOn_hopper_eZ Z0 mm) hInt1_div hInt1_grad hInt1_bdy
  have hGG2 := hGG U (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mm + 1))) • horizVec3 (horiz y))
    hU_open hclos (contDiffOn_hopper_horiz Z0 (muHop α δw / Real.tan α) mm)
    hInt2_div hInt2_grad hInt2_bdy
  have hdiv1 : (∫ x in hopperDomain Z0 H α, dotProduct ((Z0 - x 2) ^ (-mm) • eZ) ((ρ * g) • eZ)) =
      s1 ^ (-mm) * (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mm (R1 / R0) := by
    have hfn : (fun x : Vec3 => dotProduct ((Z0 - x 2) ^ (-mm) • eZ) ((ρ * g) • eZ)) =
        fun x => (ρ * g) * (Z0 - x 2) ^ (-mm) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, integral_const_mul, integral_hopperDomain_rpow hH hHZ hα mm]; ring
  have hdiv2 : (∫ x in hopperDomain Z0 H α,
      dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1))) • horizVec3 (horiz x)) ((ρ * g) • eZ)) = 0 := by
    have hfn : (fun x : Vec3 =>
        dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1))) • horizVec3 (horiz x)) ((ρ * g) • eZ)) =
        fun _ => 0 := by ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
    rw [hfn, integral_zero]
  have h12_1 := hInt1_bdy.left_of_add_measure
  have h3_1 := hInt1_bdy.right_of_add_measure
  have h1_1 := h12_1.left_of_add_measure
  have h2_1 := h12_1.right_of_add_measure
  rw [integral_add_measure h12_1 h3_1, integral_add_measure h1_1 h2_1] at hGG1
  have h12_2 := hInt2_bdy.left_of_add_measure
  have h3_2 := hInt2_bdy.right_of_add_measure
  have h1_2 := h12_2.left_of_add_measure
  have h2_2 := h12_2.right_of_add_measure
  rw [integral_add_measure h12_2 h3_2, integral_add_measure h1_2 h2_2] at hGG2
  have hb1_top : (∫ x, dotProduct ((Z0 - x 2) ^ (-mm) • eZ) (t_n x) ∂siloTopMeasure (disk2 R0)) =
      -(s0 ^ (-mm) * topSurcharge (disk2 R0) t_n) := by
    unfold siloTopMeasure at h1_1 ⊢
    unfold topSurcharge
    rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1_1.aestronglyMeasurable,
      ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three, s0, mm]
  have hb1_bot : (∫ x, dotProduct ((Z0 - x 2) ^ (-mm) • eZ) (t_n x) ∂siloBotMeasure (disk2 R1) H) =
      s1 ^ (-mm) * bottomForce (disk2 R1) H t_n := by
    unfold siloBotMeasure at h2_1 ⊢
    unfold bottomForce
    rw [integral_map (measurable_mkVec3_const H).aemeasurable h2_1.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three, s0, s1, mm]
  have hb2_top : (∫ x, dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1))) • horizVec3 (horiz x)) (t_n x) ∂siloTopMeasure (disk2 R0)) = 0 := by
    unfold siloTopMeasure at h1_2 ⊢
    rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1_2.aestronglyMeasurable]
    have hrew : (∫ p in disk2 R0, dotProduct (((muHop α δw / Real.tan α) * (Z0 - mkVec3 p 0 2) ^ (-(mm + 1))) • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
        -((muHop α δw / Real.tan α) * s0 ^ (-(mm + 1))) * topMoment (disk2 R0) t_n := by
      unfold topMoment; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, s0]; ring
    rw [hrew, hM0, mul_zero]
  have hb2_bot : (∫ x, dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1))) • horizVec3 (horiz x)) (t_n x) ∂siloBotMeasure (disk2 R1) H) =
      s1 ^ (-mm) * (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n := by
    unfold siloBotMeasure at h2_2 ⊢
    unfold bottomMoment
    rw [integral_map (measurable_mkVec3_const H).aemeasurable h2_2.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hpow : s1 ^ (-(mm + 1)) = s1 ^ (-mm) / s1 := by
      rw [show -(mm + 1) = -mm + (-1) by ring, Real.rpow_add hs1_pos, Real.rpow_neg_one, div_eq_mul_inv]
    have hcoef : muHop α δw / Real.tan α * s1 ^ (-(mm + 1)) = s1 ^ (-mm) * (muHop α δw / R1) := by
      rw [hpow]; dsimp [R1, hopperRadius, s1]; field_simp [htanα.ne', hs1_pos.ne']
    simp only [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    have hs1eq : Z0 - H = s1 := rfl
    rw [hs1eq]
    linear_combination (p 0 * t_n ![p 0, p 1, H] 0 + p 1 * t_n ![p 0, p 1, H] 1) * hcoef
  -- Wall integral equality under mobilized slip
  have hwall_eq :
      (∫ x, dotProduct ((Z0 - x 2) ^ (-mm) • eZ) (t_n x) ∂μWall) =
      ∫ x, dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1))) • horizVec3 (horiz x)) (t_n x) ∂μWall := by
    refine integral_congr_ae ?_
    filter_upwards [hWall] with x ⟨hxZ, _, σnn, τw, htr, htz, hmob⟩
    have hsz : 0 < Z0 - x 2 := sub_pos.mpr hxZ
    have hpow : (Z0 - x 2) ^ (-(mm + 1)) = (Z0 - x 2) ^ (-mm) / (Z0 - x 2) := by
      rw [show -(mm + 1) = -mm + (-1) by ring, Real.rpow_add hsz, Real.rpow_neg_one, div_eq_mul_inv]
    have h1 : dotProduct ((Z0 - x 2) ^ (-mm) • eZ) (t_n x) =
        (Z0 - x 2) ^ (-mm) * (σnn * Real.sin α + τw * Real.cos α) := by
      simp [eZ, dotProduct, Fin.sum_univ_three, htz]
    have h2 : dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1))) • horizVec3 (horiz x)) (t_n x) =
        (Z0 - x 2) ^ (-mm) * (muHop α δw * (σnn * Real.cos α - τw * Real.sin α)) := by
      have hdot : dotProduct (horizVec3 (horiz x)) (t_n x) = dotProduct (horiz x) (horiz (t_n x)) := by
        simp [horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [smul_dotProduct, smul_eq_mul, hdot, htr, hpow]
      unfold hopperRadius
      field_simp [htanα.ne', hsz.ne']
      ring
    rw [h1, h2]
    have heq := hopper_wall_eq_zero_mobilized ⟨hsum.1.le, hsum.2⟩ hδcos hmob
    linear_combination -((Z0 - x 2) ^ (-mm)) * heq
  -- Volume integral inequality via K_hop_minus_spec + horiz_virial_ge_zero
  have hvol_ge :
      (∫ x in hopperDomain Z0 H α,
        frobInner (gradVec (fun y => (Z0 - y 2) ^ (-mm) • eZ) x) (σ x)) ≤
      ∫ x in hopperDomain Z0 H α,
        frobInner (gradVec (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mm + 1))) • horizVec3 (horiz y)) x) (σ x) := by
    refine setIntegral_mono_ae_restrict hInt1_grad hInt2_grad ?_
    have hhop_meas : MeasurableSet (hopperDomain Z0 H α) := by
      have h1 : Measurable (fun x : Vec3 => vec2NormSq (horiz x)) := by
        have hfn : (fun x : Vec3 => vec2NormSq (horiz x)) = fun x => x 0 * x 0 + x 1 * x 1 := by
          ext x; simp [vec2NormSq, dotProduct, horiz, Fin.sum_univ_two]
        rw [hfn]
        exact ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).add
          ((measurable_pi_apply 1).mul (measurable_pi_apply 1))
      have h2 : Measurable (fun x : Vec3 => (hopperRadius Z0 α (x 2)) ^ 2) :=
        ((measurable_const.sub (measurable_pi_apply 2)).mul measurable_const).pow_const 2
      exact (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
        ((measurableSet_lt (measurable_pi_apply 2) measurable_const).inter (measurableSet_lt h1 h2))
    filter_upwards [ae_restrict_mem hhop_meas, hMC] with x hx hσx
    have hxZ : x 2 < Z0 := lt_trans hx.2.1 hHZ
    have hsz : 0 < Z0 - x 2 := sub_pos.mpr hxZ
    rw [frobInner_gradVec_hopper_horiz hxZ, frobInner_gradVec_hopper_eZ hxZ]
    set Km := K_hop_minus φ α δw
    obtain ⟨hKm_pos, _, _, hA⟩ := K_hop_minus_spec hφ hα hsum hsec
    have hr_le : vec2Norm (horiz x) ≤ hopperRadius Z0 α (x 2) := by
      unfold vec2Norm
      calc Real.sqrt (vec2NormSq (horiz x))
          ≤ Real.sqrt ((hopperRadius Z0 α (x 2)) ^ 2) := Real.sqrt_le_sqrt hx.2.2.le
        _ = hopperRadius Z0 α (x 2) := Real.sqrt_sq (mul_pos hsz htanα).le
    have hα0_bd : |(mm + 1) / (2 * (Z0 - x 2))| * vec2Norm (horiz x) ≤
        muHop α δw * Km + (1 / 2 : ℝ) * Real.tan α := by
      have hmm_pos : 0 < mm := by dsimp [mm, mHopMinus]; positivity
      rw [abs_of_nonneg (by positivity)]
      calc (mm + 1) / (2 * (Z0 - x 2)) * vec2Norm (horiz x)
          ≤ (mm + 1) / (2 * (Z0 - x 2)) * ((Z0 - x 2) * Real.tan α) :=
            mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = (mm + 1) * Real.tan α / 2 := by field_simp [hsz.ne']
        _ = muHop α δw * Km + (1 / 2 : ℝ) * Real.tan α := by
            dsimp [mm, mHopMinus, Km]; field_simp [htanα.ne']
    have hpt := horiz_virial_ge_zero hφ hA hσx hα0_bd
    have hrew :
        (muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1)) *
          (σ x 0 0 + σ x 1 1 + ((mm + 1) / (Z0 - x 2)) * dotProduct (horiz x) (horizShear (σ x))) -
        mm * (Z0 - x 2) ^ (-(mm + 1)) * σ x 2 2 =
        (muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1)) *
          (σ x 0 0 + σ x 1 1 + 2 * ((mm + 1) / (2 * (Z0 - x 2))) * dotProduct (horiz x) (horizShear (σ x)) -
            2 * Km * σ x 2 2) := by
      dsimp [mm, mHopMinus, Km]; field_simp [htanα.ne', hμh_pos.ne', hsz.ne']
    have hnn : 0 ≤ (muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mm + 1)) *
        (σ x 0 0 + σ x 1 1 + 2 * ((mm + 1) / (2 * (Z0 - x 2))) * dotProduct (horiz x) (horizShear (σ x)) -
          2 * Km * σ x 2 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hμh_pos.le htanα.le) (Real.rpow_pos_of_pos hsz _).le) hpt
    linarith
  rw [hdiv1, hb1_top, hb1_bot] at hGG1
  rw [hdiv2, hb2_top, hb2_bot, zero_add] at hGG2
  have hcomb :
      s1 ^ (-mm) * (bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n) ≤
        s0 ^ (-mm) * topSurcharge (disk2 R0) t_n +
        s1 ^ (-mm) * (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mm (R1 / R0) := by
    linarith
  have hs1p_pos : 0 < s1 ^ mm := Real.rpow_pos_of_pos hs1_pos mm
  have hmul := mul_le_mul_of_nonneg_left hcomb hs1p_pos.le
  have hcancel : s1 ^ mm * (s1 ^ (-mm)) = 1 := by
    rw [← Real.rpow_add hs1_pos, add_neg_cancel, Real.rpow_zero]
  have hratio : s1 ^ mm * s0 ^ (-mm) = (R1 / R0) ^ mm := by
    have hRrat : R1 / R0 = s1 / s0 := by
      dsimp [R1, R0, hopperRadius, s1, s0]; field_simp [htanα.ne']; ring
    rw [hRrat, Real.div_rpow hs1_pos.le hs0_pos.le, Real.rpow_neg hs0_pos.le, div_eq_mul_inv]
  have hL : s1 ^ mm * (s1 ^ (-mm) * (bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n)) =
      bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n := by
    rw [← mul_assoc, hcancel, one_mul]
  have hR_eq : s1 ^ mm * (s0 ^ (-mm) * topSurcharge (disk2 R0) t_n +
      s1 ^ (-mm) * (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mm (R1 / R0)) =
      (R1 / R0) ^ mm * topSurcharge (disk2 R0) t_n +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mm (R1 / R0) := by
    rw [mul_add, ← mul_assoc, hratio, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  rw [hL, hR_eq] at hmul
  exact hmul

/-- **Theorem 3(2) Height-Independent Cubic Apex-Screening Bound (`m_- > 3`)**:
for every `0 < R₁ < R₀` and `m > 3`, `0 < Phi_m m (R₁ / R₀) < 1 / (m - 3)`, so whenever
`Q₀ = 0`, Eq. (3B) yields the strict height-independent cubic bound
`F(H) - (μ_h / R₁) M(H) < ρ g π R₁³ / ((m_- - 3) tan α)`. -/
theorem theorem_3_2_cubic_apex_screening
    {R1 R0 ρ g α m μh F M : ℝ}
    (hR1 : 0 < R1) (hR : R1 < R0) (hρg : 0 < ρ * g)
    (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (h3B : F - (μh / R1) * M ≤ (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) :
    F - (μh / R1) * M < ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α) := by
  have htanα := tan_pos_of_mem_Ioo hα
  have hu_pos : 0 < R1 / R0 := div_pos hR1 (lt_trans hR1 hR)
  have hphi_lt : Phi_m m (R1 / R0) < 1 / (m - 3) := by
    unfold Phi_m
    rw [ite_eq_right_iff.mpr (fun h => by linarith)]
    have hpow_pos : 0 < (R1 / R0) ^ (m - 3) := Real.rpow_pos_of_pos hu_pos (m - 3)
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hfac_pos : 0 < ρ * g * Real.pi * R1 ^ 3 / Real.tan α := by positivity
  calc F - (μh / R1) * M
      ≤ (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0) := h3B
    _ < (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * (1 / (m - 3)) :=
        mul_lt_mul_of_pos_left hphi_lt hfac_pos
    _ = ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α) := by
        rw [div_mul_div_comm, mul_one, mul_comm (Real.tan α)]

/-! ## 5. Theorem 3(3): Outlet Eikonal Floor & Necessary Cohesive Arch Span -/

/-- **Theorem 3(3) (Outlet Eikonal Floor and Necessary Cohesive Arch Span, Eq. `eq:thm3C`).**
Applies Theorem 1(1B) on the inscribed eikonal cone above the circular outlet `disk2 R₁`
(which stays inside `Ω` for every `α ∈ [0, π/2)` whenever `H ≥ R₁ cot φ`). -/
theorem theorem_3_3_outlet_eikonal_floor
    {R1 H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR1 : 0 < R1) (hρg : 0 < ρ * g) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R1 / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (disk2 R1) H φ c σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ)) (eikonalSolid (disk2 R1) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x)) (eikonalBoundaryMeasure (disk2 R1) H φ)) :
    bottomForce (disk2 R1) H t_n ≥
      Real.pi * R1 ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R1 - c) ∧
    (bottomForce (disk2 R1) H t_n = 0 → R1 ≤ 3 * c / (ρ * g)) := by
  have hd := theorem_1B_disk_floor hR1 hφ hdeep hEik hInt_div hInt_bdy
  exact ⟨hd.1, hd.2 hρg⟩

/-! ## 6. Theorem 3(4): Continuous Cylindrical Limits (`α → 0⁺`) -/

/-- Exact cylindrical limit identities at `α = 0` (`tan α = 0`, `μ_h = tan δ_w`):
`K_hop^+(φ, 0, δ_w) = K_+(φ, tan δ_w)` and `K_hop^-(φ, 0, δ_w) = K_-(φ, tan δ_w)`. -/
theorem theorem_3_4_cylindrical_limit_roots
    {φ δw : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    K_hop_plus φ 0 δw = K_plus φ (Real.tan δw) ∧
    K_hop_minus φ 0 δw = K_minus φ (Real.tan δw) := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  constructor
  · unfold K_hop_plus K_plus muHop
    simp only [zero_add, Real.tan_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
    have hdisc : (2 + Real.sin φ + Real.sin φ ^ 2) ^ 2 -
        4 * (Real.cos φ ^ 2 - Real.tan δw ^ 2 * Real.sin φ ^ 2) * (1 + Real.sin φ) =
        Real.sin φ ^ 2 * ((3 + Real.sin φ) ^ 2 + 4 * Real.tan δw ^ 2 * (1 + Real.sin φ)) := by
      rw [hcsq]; ring
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  · unfold K_hop_minus K_minus muHop
    simp only [zero_add, Real.tan_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
    have hdisc : (2 - Real.sin φ + Real.sin φ ^ 2) ^ 2 -
        4 * (Real.cos φ ^ 2 - Real.tan δw ^ 2 * Real.sin φ ^ 2) * (1 - Real.sin φ) =
        Real.sin φ ^ 2 * ((3 - Real.sin φ) ^ 2 + 4 * Real.tan δw ^ 2 * (1 - Real.sin φ)) := by
      rw [hcsq]; ring
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]

end GranularArching
