-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Lemmas.Thresholds
public import GranularArching.Theorems.Hopper

/-!
# Thresholds in Lemma 3 and Theorems 1(1A), 2(2A) and 3(1–2)

The silo thresholds extend continuously to the Rankine coefficients at zero wall
friction and satisfy the small-angle expansions in Lemma 3(3). Each hopper threshold
is unique in its stated range and gives a sharp trace test, including when the
second equation is linear. The logarithmic value of the self-weight factor is the
continuous extension in the exponent.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology
open Set Filter

namespace GranularArching

/-! ## Vanishing wall friction -/

/-- The upper threshold is continuous wherever its denominator is nonzero. -/
theorem continuousAt_K_plus {φ η : ℝ}
    (h : Real.cos φ ^ 2 - η ^ 2 * Real.sin φ ^ 2 ≠ 0) :
    ContinuousAt (K_plus φ) η := by
  unfold K_plus
  refine ContinuousAt.div ?_ ?_ (mul_ne_zero (by norm_num) h)
  · fun_prop
  · fun_prop

/-- The rationalized lower threshold has no singularity in the wall parameter. -/
theorem continuous_K_minus {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    Continuous (K_minus φ) := by
  have hs := sin_pos_of_mem_Ioo hφ
  have htwo : 0 < 2 - Real.sin φ := by linarith [sin_lt_one_of_mem_Ioo hφ]
  unfold K_minus
  refine Continuous.div continuous_const (by fun_prop) ?_
  intro η
  exact ne_of_gt (by positivity)

/-- Two-sided form of the zero-friction limit in Theorem 1(1A). -/
theorem tendsto_K_plus_zero {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    Tendsto (K_plus φ) (𝓝 0) (𝓝 (K_p φ)) := by
  rw [← K_plus_zero hφ]
  exact (continuousAt_K_plus (by simp [(cos_pos_of_mem_Ioo hφ).ne'])).tendsto

/-- Two-sided form of the zero-friction limit in Theorem 2(2A). -/
theorem tendsto_K_minus_zero {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    Tendsto (K_minus φ) (𝓝 0) (𝓝 (K_a φ)) := by
  rw [← K_minus_zero hφ]
  exact (continuous_K_minus hφ).continuousAt.tendsto

/-- Theorem 1(1A) for a centered circle, where the geometric parameter is `μw`. -/
theorem theorem_1A_K_plus_limit {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    Tendsto (fun μw => K_plus φ μw) (𝓝[>] 0) (𝓝 (K_p φ)) :=
  (tendsto_K_plus_zero hφ).mono_left nhdsWithin_le_nhds

/-- Theorem 1(1A) with the centered square's corner factor. -/
theorem theorem_1A_square_K_plus_limit {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    Tendsto (fun μw => K_plus φ (Real.sqrt 2 * μw / Real.sqrt (1 - μw ^ 2)))
      (𝓝[>] 0) (𝓝 (K_p φ)) := by
  have hη : ContinuousAt (fun μw : ℝ => Real.sqrt 2 * μw / Real.sqrt (1 - μw ^ 2)) 0 := by
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have ht : Tendsto (fun μw : ℝ => Real.sqrt 2 * μw / Real.sqrt (1 - μw ^ 2))
      (𝓝 0) (𝓝 0) := by simpa using hη.tendsto
  exact ((tendsto_K_plus_zero hφ).comp ht).mono_left nhdsWithin_le_nhds

/-- Theorem 2(2A) for fixed support supremum `Hsup` and outer radius `Rmax`. -/
theorem theorem_2A_K_minus_limit {φ Hsup : ℝ} (Rmax : ℝ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hHsup : 0 < Hsup) :
    Tendsto (fun μw => K_minus φ ((μw / Hsup) * Rmax)) (𝓝[>] 0) (𝓝 (K_a φ)) := by
  have hη : Tendsto (fun μw : ℝ => (μw / Hsup) * Rmax) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun μw : ℝ => μw) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.div tendsto_const_nhds hHsup.ne').mul (tendsto_const_nhds (x := Rmax))
  exact (tendsto_K_minus_zero hφ).comp hη

/-- Lemma 3(2). At `η = cot φ` the rationalized threshold is exactly the root
of the remaining linear equation. -/
theorem K_minus_at_cot {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    K_minus φ (1 / Real.tan φ) =
      (1 - Real.sin φ) / (2 - Real.sin φ + Real.sin φ ^ 2) := by
  let s := Real.sin φ
  have hs : 0 < s := sin_pos_of_mem_Ioo hφ
  have htwo : 0 < 2 - s := by
    have hs1 : s < 1 := sin_lt_one_of_mem_Ioo hφ
    linarith
  have hrad : s * Real.sqrt ((3 - s) ^ 2 + 4 * (1 / Real.tan φ) ^ 2 * (1 - s)) =
      2 - s + s ^ 2 := by
    have hs1 : 0 < 1 - s := sub_pos.mpr (sin_lt_one_of_mem_Ioo hφ)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.tan_eq_sin_div_cos, one_div_div]
    change s ^ 2 * ((3 - s) ^ 2 + 4 * (Real.cos φ / s) ^ 2 * (1 - s)) = _
    rw [div_pow, show Real.cos φ ^ 2 = 1 - s ^ 2 by
      dsimp [s]; linarith [Real.sin_sq_add_cos_sq φ]]
    field_simp
    ring
  unfold K_minus
  rw [hrad, ← two_mul]
  exact mul_div_mul_left _ _ (by norm_num)

section Asymptotics

open Asymptotics

private theorem threshold_sqrt_differentiable {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (h : 0 < f 0) :
    DifferentiableAt ℝ (fun s => Real.sqrt (f s)) 0 := by
  simp_rw [Real.sqrt_eq_rpow]
  exact hf.rpow_const (Or.inl h.ne')

-- Both thresholds depend on η through η².
private theorem quadratic_error_at_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    (fun η : ℝ => f (η ^ 2) - f 0) =O[𝓝 0] (fun η => η ^ 2) := by
  have ht : Tendsto (fun η : ℝ => η ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2
  simpa only [Function.comp_def, sub_zero] using hf.isBigO_sub.comp_tendsto ht

/-- Theorem 1(1A). In a centered circle the error in the passive ratio is
quadratic in `μw = η` as wall friction vanishes. -/
theorem K_plus_sub_K_p_isBigO {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (fun η => K_plus φ η - K_p φ) =O[𝓝 0] (fun η => η ^ 2) := by
  let s := Real.sin φ
  let R := fun t : ℝ => Real.sqrt ((3 + s) ^ 2 + 4 * t * (1 + s))
  let f := fun t : ℝ => (2 + s + s ^ 2 + s * R t) / (2 * (Real.cos φ ^ 2 - t * s ^ 2))
  have hs : 0 < s := sin_pos_of_mem_Ioo hφ
  have hR : DifferentiableAt ℝ R 0 := by
    unfold R
    exact threshold_sqrt_differentiable (by fun_prop) (by simp; positivity)
  have hf : DifferentiableAt ℝ f 0 := by
    unfold f
    exact DifferentiableAt.div (by fun_prop) (by fun_prop)
      (by simp [(cos_pos_of_mem_Ioo hφ).ne'])
  have h0 : f 0 = K_p φ := by
    simpa [f, R, s, K_plus] using K_plus_zero hφ
  rw [← h0]
  exact quadratic_error_at_zero hf

/-- Theorem 2(2A). The error in the active ratio is quadratic in `η`, which is
proportional to wall friction at fixed section geometry. -/
theorem K_minus_sub_K_a_isBigO {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (fun η => K_minus φ η - K_a φ) =O[𝓝 0] (fun η => η ^ 2) := by
  let s := Real.sin φ
  let R := fun t : ℝ => Real.sqrt ((3 - s) ^ 2 + 4 * t * (1 - s))
  let f := fun t : ℝ => 2 * (1 - s) / (2 - s + s ^ 2 + s * R t)
  have hs : 0 < s := sin_pos_of_mem_Ioo hφ
  have hs1 : s < 1 := sin_lt_one_of_mem_Ioo hφ
  have hR : DifferentiableAt ℝ R 0 := by
    unfold R
    exact threshold_sqrt_differentiable (by fun_prop)
      (by simp only [mul_zero, zero_mul, add_zero]; exact sq_pos_of_pos (by linarith))
  have hf : DifferentiableAt ℝ f 0 := by
    have htwo : 0 < 2 - s := by linarith
    unfold f
    refine DifferentiableAt.div (differentiableAt_const _) (by fun_prop) ?_
    unfold R
    positivity
  have h0 : f 0 = K_a φ := by
    simpa [f, R, s, K_minus] using K_minus_zero hφ
  rw [← h0]
  exact quadratic_error_at_zero hf

/-! ## Lemma 3(3). Small internal friction angle -/

-- Extract one factor of sin φ exactly. Differentiability of A / B at zero
-- gives the remaining factor in the error bound.
private theorem threshold_expansion {K A B : ℝ → ℝ} {c : ℝ}
    (hA : DifferentiableAt ℝ A 0) (hB : DifferentiableAt ℝ B 0)
    (hb : B 0 ≠ 0) (hc : A 0 / B 0 = c)
    (hK : ∀ φ, K φ = (B (Real.sin φ) + Real.sin φ * A (Real.sin φ)) / B (Real.sin φ)) :
    (fun φ => K φ - (1 + c * Real.sin φ)) =O[𝓝[>] 0] (fun φ => Real.sin φ ^ 2) := by
  have hs : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto Real.sin (𝓝 0) (𝓝 0) := by simpa using Real.continuous_sin.tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ φ in 𝓝[>] (0 : ℝ), B (Real.sin φ) ≠ 0 :=
    hs.eventually (hB.continuousAt.eventually_ne hb)
  have hdiff : DifferentiableAt ℝ (fun s => A s / B s) 0 := hA.div hB hb
  have h := (isBigO_refl Real.sin (𝓝[>] 0)).mul (hdiff.isBigO_sub.comp_tendsto hs)
  refine h.congr' ?_ ?_
  · filter_upwards [he] with φ hφ
    simp only [Function.comp_apply, hK, hc]
    field_simp
    ring
  · filter_upwards with φ
    simp [pow_two]

/-- Lemma 3(3), upper threshold. The error is of order `sin² φ` at fixed `η`. -/
theorem K_plus_small_angle (η : ℝ) :
    (fun φ => K_plus φ η - (1 + (1 + Real.sqrt (9 + 4 * η ^ 2)) / 2 * Real.sin φ))
      =O[𝓝[>] 0] (fun φ => Real.sin φ ^ 2) := by
  let R := fun s : ℝ => Real.sqrt ((3 + s) ^ 2 + 4 * η ^ 2 * (1 + s))
  let A := fun s : ℝ => 1 + R s + (3 + 2 * η ^ 2) * s
  let B := fun s : ℝ => 2 * (1 - s ^ 2 - η ^ 2 * s ^ 2)
  have hR : DifferentiableAt ℝ R 0 := by
    unfold R
    exact threshold_sqrt_differentiable (by fun_prop) (by norm_num; positivity)
  have hA : DifferentiableAt ℝ A 0 := by unfold A; fun_prop
  have hB : DifferentiableAt ℝ B 0 := by unfold B; fun_prop
  refine threshold_expansion (K := fun φ => K_plus φ η) hA hB (by norm_num [B]) ?_ ?_
  · norm_num [A, B, R]
  · intro φ
    unfold K_plus
    rw [show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
    dsimp [A, B, R]
    ring

/-- Lemma 3(3), rationalized lower threshold with the opposite linear term. -/
theorem K_minus_small_angle (η : ℝ) :
    (fun φ => K_minus φ η - (1 - (1 + Real.sqrt (9 + 4 * η ^ 2)) / 2 * Real.sin φ))
      =O[𝓝[>] 0] (fun φ => Real.sin φ ^ 2) := by
  let R := fun s : ℝ => Real.sqrt ((3 - s) ^ 2 + 4 * η ^ 2 * (1 - s))
  let A := fun s : ℝ => -(1 + R s + s)
  let B := fun s : ℝ => 2 - s + s ^ 2 + s * R s
  have hR : DifferentiableAt ℝ R 0 := by
    unfold R
    exact threshold_sqrt_differentiable (by fun_prop) (by norm_num; positivity)
  have hA : DifferentiableAt ℝ A 0 := by unfold A; fun_prop
  have hB : DifferentiableAt ℝ B 0 := by unfold B; fun_prop
  simp only [sub_eq_add_neg, ← neg_mul]
  refine threshold_expansion (K := fun φ => K_minus φ η) hA hB (by norm_num [B]) ?_ ?_
  · norm_num [A, B, R]
    ring
  · intro φ
    unfold K_minus
    dsimp [A, B, R]
    ring

end Asymptotics

/-! ## The hopper self-weight factor -/

/-- Theorem 3. Positivity holds for every real exponent, including `m = 3`. -/
theorem Phi_m_pos {m u : ℝ} (hu : 0 < u) (hu1 : u < 1) : 0 < Phi_m m u := by
  unfold Phi_m
  split
  · exact Real.log_pos ((lt_div_iff₀ hu).mpr (by simpa))
  next hm =>
    rcases lt_or_gt_of_ne hm with h | h
    · have hn := sub_neg.mpr h
      exact div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu hu1 hn)) hn
    · have hp := sub_pos.mpr h
      exact div_pos (sub_pos.mpr (Real.rpow_lt_one hu.le hu1 hp)) hp

/-- At the exceptional exponent the quotient is the derivative of `1 - u^(m-3)`. -/
theorem continuousAt_Phi_m_three {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun m => Phi_m m u) 3 := by
  have hd : HasDerivAt (fun m : ℝ => 1 - u ^ (m - 3)) (Real.log (1 / u)) 3 := by
    simpa [one_div, Real.log_inv] using
      (((hasDerivAt_id' (3 : ℝ)).sub_const 3).const_rpow hu).const_sub 1
  have heq : (fun m => Phi_m m u) =
      Function.update (fun m : ℝ => ((1 - u ^ (m - 3)) - (1 - u ^ ((3 : ℝ) - 3))) /
        (m - 3)) 3 (Real.log (1 / u)) := by
    funext m
    by_cases hm : m = 3
    · subst m
      simp [Phi_m]
    · simp [Phi_m, hm]
  rw [heq]
  exact hd.continuousAt_div

/-- The two branches together are continuous in the exponent for positive radius ratio. -/
theorem continuous_Phi_m {u : ℝ} (hu : 0 < u) :
    Continuous (fun m => Phi_m m u) := by
  refine continuous_iff_continuousAt.mpr fun m => ?_
  by_cases hm : m = 3
  · subst m
    exact continuousAt_Phi_m_three hu
  have h : ContinuousAt (fun x : ℝ => (1 - u ^ (x - 3)) / (x - 3)) m := by
    refine ContinuousAt.div ?_ (by fun_prop) (sub_ne_zero.mpr hm)
    exact continuousAt_const.sub (continuousAt_const.rpow
      (continuousAt_id.sub continuousAt_const) (Or.inl hu.ne'))
  apply h.congr
  filter_upwards [eventually_ne_nhds hm] with x hx
  simp [Phi_m, hx]

/-! ## The two hopper equations -/

/-- Left side of the equation for the lower load bound in Theorem 3(1). -/
def hopperPlusPoly (φ α δw K : ℝ) : ℝ :=
  (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) * K ^ 2 -
    (2 + Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) * K +
    (1 + Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2)

/-- Left side of the equation for the upper load bound in Theorem 3(2). -/
def hopperMinusPoly (φ α δw K : ℝ) : ℝ :=
  (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) * K ^ 2 -
    (2 - Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) * K +
    (1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2)

/-- The first polynomial as a difference of squares in the shifted trace test. -/
theorem hopperPlusPoly_eq (φ α δw K : ℝ) :
    hopperPlusPoly φ α δw K = (K - (1 + Real.sin φ / 2)) ^ 2 -
      Real.sin φ ^ 2 * ((K + 1 / 2) ^ 2 + (muHop α δw * K + Real.tan α / 2) ^ 2) := by
  unfold hopperPlusPoly
  rw [show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
  ring

/-- The second polynomial as a difference of squares in the shifted trace test. -/
theorem hopperMinusPoly_eq (φ α δw K : ℝ) :
    hopperMinusPoly φ α δw K = (1 - Real.sin φ / 2 - K) ^ 2 -
      Real.sin φ ^ 2 * ((K + 1 / 2) ^ 2 + (muHop α δw * K + Real.tan α / 2) ^ 2) := by
  unfold hopperMinusPoly
  rw [show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
  ring

private theorem quadratic_factor_of_root {a b c t R : ℝ} (ha : 0 < a) (ht : t < R)
    (hneg : a * t ^ 2 - b * t + c < 0) (hR : a * R ^ 2 - b * R + c = 0) :
    ∃ r : ℝ, r < t ∧ ∀ x : ℝ, a * x ^ 2 - b * x + c = a * (x - r) * (x - R) := by
  let r := b / a - R
  have hb : a * (r + R) = b := by
    dsimp [r]
    rw [sub_add_cancel, mul_div_cancel₀ _ ha.ne']
  have hfac (x : ℝ) : a * x ^ 2 - b * x + c = a * (x - r) * (x - R) := by
    linear_combination hR + (x - R) * hb
  refine ⟨r, ?_, hfac⟩
  rw [hfac, mul_assoc] at hneg
  by_contra! h
  exact hneg.not_ge (mul_nonneg ha.le
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr ht.le)))

section Hopper

variable {φ α δw : ℝ}
  (hφ : 0 < φ ∧ φ < Real.pi / 2)
  (hα : 0 < α ∧ α < Real.pi / 2)
  (hsum : 0 < α + δw ∧ α + δw < Real.pi / 2)

private theorem hopperPlusPoly_mid_neg (α δw : ℝ) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    hopperPlusPoly φ α δw (1 + Real.sin φ / 2) < 0 := by
  have hs := sin_pos_of_mem_Ioo hφ
  rw [hopperPlusPoly_eq, sub_self, zero_pow (by decide : 2 ≠ 0), sub_lt_self_iff]
  positivity

include hφ hsum

/-- The sign test for the common quadratic coefficient in Theorem 3. -/
theorem hopper_leading_pos_iff :
    0 < Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2 ↔
      muHop α δw < 1 / Real.tan φ := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  rw [sub_pos, ← mul_pow, sq_lt_sq₀ (mul_pos hμ hs).le hc.le,
    Real.tan_eq_sin_div_cos, one_div_div, lt_div_iff₀ hs]

/-- At the cotangent cutoff both equations become linear. -/
theorem hopper_leading_zero_iff :
    Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2 = 0 ↔
      muHop α δw = 1 / Real.tan φ := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  rw [sub_eq_zero, ← mul_pow, sq_eq_sq₀ hc.le (mul_pos hμ hs).le,
    Real.tan_eq_sin_div_cos, one_div_div, eq_div_iff hs.ne', eq_comm]

omit hsum in
include hα in
/-- The secant restriction in Theorem 3(2) is exactly positivity at the left endpoint. -/
theorem hopperMinusPoly_zero_pos_iff (δw : ℝ) :
    0 < hopperMinusPoly φ α δw 0 ↔ 1 / Real.cos α < 2 / Real.sin φ - 1 := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hα
  have hmid : 0 < 1 - Real.sin φ / 2 := by linarith [sin_lt_one_of_mem_Ioo hφ]
  have hsec : (1 / 2 : ℝ) ^ 2 + (Real.tan α / 2) ^ 2 = (1 / Real.cos α / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linarith [Real.sin_sq_add_cos_sq α]
  rw [hopperMinusPoly_eq, sub_zero, zero_add, mul_zero, zero_add, hsec, sub_pos,
    ← mul_pow, sq_lt_sq₀ (by positivity) hmid.le, lt_sub_iff_add_lt, lt_sub_iff_add_lt,
    lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

include hα

/-- Theorem 3(1). The second root lies strictly below the printed cutoff. -/
theorem K_hop_plus_factor (hμh : muHop α δw < 1 / Real.tan φ) :
    ∃ r : ℝ, r < 1 + Real.sin φ / 2 ∧ ∀ K : ℝ,
      hopperPlusPoly φ α δw K = (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) *
        (K - r) * (K - K_hop_plus φ α δw) := by
  obtain ⟨hR, hroot, _⟩ := K_hop_plus_spec hφ hα hsum hμh
  have ha := (hopper_leading_pos_iff hφ hsum).mpr hμh
  exact quadratic_factor_of_root ha hR (hopperPlusPoly_mid_neg α δw hφ) hroot

/-- Theorem 3(1). The larger root is characterized by its equation and range. -/
theorem K_hop_plus_unique (hμh : muHop α δw < 1 / Real.tan φ)
    {K : ℝ} (hK : 1 + Real.sin φ / 2 < K) (heq : hopperPlusPoly φ α δw K = 0) :
    K = K_hop_plus φ α δw := by
  obtain ⟨r, hr, hfac⟩ := K_hop_plus_factor hφ hα hsum hμh
  have ha := ((hopper_leading_pos_iff hφ hsum).mpr hμh).ne'
  rw [hfac] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
    (mul_ne_zero ha (sub_ne_zero.mpr (hr.trans hK).ne')))

/-- Theorem 3(2). On the entire closed interval the polynomial decreases strictly,
regardless of the sign of its leading coefficient. -/
theorem hopperMinusPoly_strictAntiOn :
    StrictAntiOn (hopperMinusPoly φ α δw) (Icc 0 (1 - Real.sin φ / 2)) := by
  intro x hx y hy hxy
  have hs := sin_pos_of_mem_Ioo hφ
  have ht := tan_pos_of_mem_Ioo hα
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  let a := Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2
  let b := 2 - Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2
  have ha : a ≤ 1 := by
    dsimp [a]
    linarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ),
      mul_nonneg (sq_nonneg (muHop α δw)) (sq_nonneg (Real.sin φ))]
  have hb : 2 - Real.sin φ < b := by
    dsimp [b]
    exact lt_trans (lt_add_of_pos_right _ (by positivity)) (lt_add_of_pos_right _ (by positivity))
  have hlt : a * (x + y) < b := calc
    _ ≤ 1 * (x + y) := mul_le_mul_of_nonneg_right ha (add_nonneg hx.1 hy.1)
    _ ≤ 2 - Real.sin φ := by linarith [hx.2, hy.2]
    _ < b := hb
  have hdiff : hopperMinusPoly φ α δw x - hopperMinusPoly φ α δw y =
      (y - x) * (b - a * (x + y)) := by
    unfold hopperMinusPoly
    dsimp [a, b]
    ring
  rw [← sub_pos, hdiff]
  exact mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hlt)

/-- Theorem 3(2). No nondegeneracy assumption on the quadratic is needed. -/
theorem K_hop_minus_unique (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1)
    {K : ℝ} (hK : 0 < K) (hK' : K < 1 - Real.sin φ / 2)
    (heq : hopperMinusPoly φ α δw K = 0) : K = K_hop_minus φ α δw := by
  obtain ⟨hR, hR', hroot, _⟩ := K_hop_minus_spec hφ hα hsum hsec
  exact (hopperMinusPoly_strictAntiOn hφ hα hsum).injOn
    ⟨hK.le, hK'.le⟩ ⟨hR.le, hR'.le⟩ (heq.trans hroot.symm)

/-- In the degenerate case the rationalized expression gives the unique solution
of the linear equation on all of `ℝ`, even before imposing the secant condition. -/
theorem K_hop_minus_linear (hdeg : muHop α δw = 1 / Real.tan φ) :
    K_hop_minus φ α δw =
      (1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2) /
      (2 - Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) ∧
    ∀ K : ℝ, hopperMinusPoly φ α δw K = 0 ↔ K = K_hop_minus φ α δw := by
  have ha := (hopper_leading_zero_iff hφ hsum).mpr hdeg
  let b := 2 - Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2
  let c := 1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2
  have hb : 0 < b := by
    have ht := tan_pos_of_mem_Ioo hα
    have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
    have htwo : 0 < 2 - Real.sin φ := by linarith [sin_lt_one_of_mem_Ioo hφ]
    dsimp [b]
    positivity
  have hval : K_hop_minus φ α δw = c / b := by
    change 2 * c / (b + Real.sqrt (b ^ 2 -
      4 * (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) * c)) = _
    rw [ha, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hb.le, ← two_mul]
    exact mul_div_mul_left _ _ (by norm_num)
  refine ⟨hval, fun K => ?_⟩
  rw [hval, eq_div_iff hb.ne']
  change (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) * K ^ 2 - b * K + c = 0 ↔ _
  rw [ha, zero_mul]
  constructor <;> intro h <;> linarith

private theorem hopperPlusPoly_requires_cutoff {K : ℝ} (hK : 1 + Real.sin φ / 2 < K)
    (hq : 0 ≤ hopperPlusPoly φ α δw K) : muHop α δw < 1 / Real.tan φ := by
  apply (hopper_leading_pos_iff hφ hsum).mp
  by_contra! ha
  let t := 1 + Real.sin φ / 2
  have hs := sin_pos_of_mem_Ioo hφ
  have ht : 0 < t := by dsimp [t]; positivity
  have htan := tan_pos_of_mem_Ioo hα
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hb : 0 < 2 + Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2 :=
    by positivity
  have hsquare : t ^ 2 < K ^ 2 := pow_lt_pow_left₀ hK ht.le (by decide)
  have hneg : hopperPlusPoly φ α δw t < 0 := hopperPlusPoly_mid_neg α δw hφ
  unfold hopperPlusPoly at hq hneg
  linarith only [hq, hneg, mul_nonpos_of_nonpos_of_nonneg ha (sub_pos.mpr hsquare).le,
    mul_pos hb (sub_pos.mpr (show t < K from hK))]

/-- Theorem 3(1). The cotangent restriction is necessary and sufficient for
existence of a unique root above `1 + sin φ / 2`. -/
theorem K_hop_plus_existsUnique_iff :
    (∃! K : ℝ, 1 + Real.sin φ / 2 < K ∧ hopperPlusPoly φ α δw K = 0) ↔
      muHop α δw < 1 / Real.tan φ := by
  constructor
  · rintro ⟨K, ⟨hK, hq⟩, _⟩
    exact hopperPlusPoly_requires_cutoff hφ hα hsum hK hq.ge
  · intro hμh
    obtain ⟨hR, hroot, _⟩ := K_hop_plus_spec hφ hα hsum hμh
    exact ⟨K_hop_plus φ α δw, ⟨hR, hroot⟩,
      fun _ h => K_hop_plus_unique hφ hα hsum hμh h.1 h.2⟩

/-- Theorem 3(2). The secant restriction is necessary and sufficient for
existence of a unique root in the open interval, including the linear case. -/
theorem K_hop_minus_existsUnique_iff :
    (∃! K : ℝ, 0 < K ∧ K < 1 - Real.sin φ / 2 ∧ hopperMinusPoly φ α δw K = 0) ↔
      1 / Real.cos α < 2 / Real.sin φ - 1 := by
  constructor
  · rintro ⟨K, ⟨hK, hK', hq⟩, _⟩
    apply (hopperMinusPoly_zero_pos_iff hφ hα δw).mp
    exact hq ▸ (hopperMinusPoly_strictAntiOn hφ hα hsum)
      ⟨le_rfl, (hK.trans hK').le⟩ ⟨hK.le, hK'.le⟩ hK
  · intro hsec
    obtain ⟨hR, hR', hroot, _⟩ := K_hop_minus_spec hφ hα hsum hsec
    exact ⟨K_hop_minus φ α δw, ⟨hR, hR', hroot⟩,
      fun _ h => K_hop_minus_unique hφ hα hsum hsec h.1 h.2.1 h.2.2⟩

/-! ## Exact trace tests for the shifted shear interval -/

omit hφ hα hsum in
private theorem shear_interval_sq_iff {s K w d : ℝ} (hs : 0 < s)
    (hK : 0 < K) (hw : 0 ≤ w) :
    (∀ ξ : ℝ, |ξ| ≤ w → s * Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2) ≤ d) ↔
      0 < d ∧ 0 ≤ d ^ 2 - s ^ 2 * ((K + 1 / 2) ^ 2 + w ^ 2) := by
  have hpos : 0 < s * Real.sqrt ((K + 1 / 2) ^ 2 + w ^ 2) := by positivity
  have hsq : (s * Real.sqrt ((K + 1 / 2) ^ 2 + w ^ 2)) ^ 2 =
      s ^ 2 * ((K + 1 / 2) ^ 2 + w ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [sub_nonneg, ← hsq]
  constructor
  · intro h
    have hmax := h w (abs_of_nonneg hw).le
    exact ⟨hpos.trans_le hmax, pow_le_pow_left₀ hpos.le hmax 2⟩
  · rintro ⟨hd, h⟩ ξ hξ
    have hle : ξ ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add_right hle _)) hs.le)
      ((sq_le_sq₀ hpos.le hd.le).mp h)

/-- Theorem 3(1), Step 4. The larger root is the least admissible positive `K`. -/
theorem K_hop_plus_cone_iff {K : ℝ} (hK : 0 < K) :
    (∀ ξ : ℝ, |ξ| ≤ muHop α δw * K + Real.tan α / 2 →
      ∀ σ : Mat3, InMohrCoulombZero φ σ → (A_mat K ξ * σ).trace ≤ 0) ↔
      muHop α δw < 1 / Real.tan φ ∧ K_hop_plus φ α δw ≤ K := by
  have ht := tan_pos_of_mem_Ioo hα
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hw : 0 ≤ muHop α δw * K + Real.tan α / 2 := by positivity
  simp only [A_mat_upper_iff hφ hK]
  rw [shear_interval_sq_iff (sin_pos_of_mem_Ioo hφ) hK hw, ← hopperPlusPoly_eq, sub_pos]
  constructor
  · rintro ⟨hmid, hq⟩
    have hcut := hopperPlusPoly_requires_cutoff hφ hα hsum hmid hq
    obtain ⟨r, hr, hfac⟩ := K_hop_plus_factor hφ hα hsum hcut
    have ha := (hopper_leading_pos_iff hφ hsum).mpr hcut
    rw [hfac] at hq
    exact ⟨hcut, sub_nonneg.mp (nonneg_of_mul_nonneg_right hq
      (mul_pos ha (sub_pos.mpr (hr.trans hmid))))⟩
  · rintro ⟨hcut, hle⟩
    have hmid := (K_hop_plus_spec hφ hα hsum hcut).1.trans_le hle
    obtain ⟨r, hr, hfac⟩ := K_hop_plus_factor hφ hα hsum hcut
    have ha := (hopper_leading_pos_iff hφ hsum).mpr hcut
    rw [hfac]
    exact ⟨hmid, mul_nonneg (mul_pos ha (sub_pos.mpr (hr.trans hmid))).le (sub_nonneg.mpr hle)⟩

/-- Theorem 3(2), Step 4. The rationalized root is the greatest admissible positive `K`. -/
theorem K_hop_minus_cone_iff {K : ℝ} (hK : 0 < K) :
    (∀ ξ : ℝ, |ξ| ≤ muHop α δw * K + Real.tan α / 2 →
      ∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A_mat K ξ * σ).trace) ↔
      1 / Real.cos α < 2 / Real.sin φ - 1 ∧ K ≤ K_hop_minus φ α δw := by
  have ht := tan_pos_of_mem_Ioo hα
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hw : 0 ≤ muHop α δw * K + Real.tan α / 2 := by positivity
  have hanti := hopperMinusPoly_strictAntiOn hφ hα hsum
  simp only [A_mat_lower_iff hφ hK]
  rw [shear_interval_sq_iff (sin_pos_of_mem_Ioo hφ) hK hw, ← hopperMinusPoly_eq, sub_pos]
  constructor
  · rintro ⟨hmid, hq⟩
    have hmem : K ∈ Icc 0 (1 - Real.sin φ / 2) := ⟨hK.le, hmid.le⟩
    have hsec := (hopperMinusPoly_zero_pos_iff hφ hα δw).mp
      (hq.trans_lt (hanti ⟨le_rfl, (hK.trans hmid).le⟩ hmem hK))
    obtain ⟨hR, hR', hroot, _⟩ := K_hop_minus_spec hφ hα hsum hsec
    exact ⟨hsec, (hanti.le_iff_ge ⟨hR.le, hR'.le⟩ hmem).mp (hroot.le.trans hq)⟩
  · rintro ⟨hsec, hle⟩
    obtain ⟨hR, hR', hroot, _⟩ := K_hop_minus_spec hφ hα hsum hsec
    have hmid := hle.trans_lt hR'
    exact ⟨hmid, hroot.ge.trans (hanti.antitoneOn ⟨hK.le, hmid.le⟩ ⟨hR.le, hR'.le⟩ hle)⟩

/-- The power chosen for the lower load bound is positive. -/
theorem mHopPlus_pos (hμh : muHop α δw < 1 / Real.tan φ) : 0 < mHopPlus φ α δw := by
  have ht := tan_pos_of_mem_Ioo hα
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hs := sin_pos_of_mem_Ioo hφ
  have hK : 0 < K_hop_plus φ α δw :=
    lt_trans (by positivity) (K_hop_plus_spec hφ hα hsum hμh).1
  unfold mHopPlus
  positivity

/-- The power chosen for the upper load bound is positive. -/
theorem mHopMinus_pos (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1) :
    0 < mHopMinus φ α δw := by
  have ht := tan_pos_of_mem_Ioo hα
  have hμ : 0 < muHop α δw := tan_pos_of_mem_Ioo hsum
  have hK := (K_hop_minus_spec hφ hα hsum hsec).1
  unfold mHopMinus
  positivity

end Hopper

end GranularArching
