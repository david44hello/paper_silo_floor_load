-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.HopperLimit

/-!
# Theorem 3(4) — Continuous cylindrical limits

The lower law requires `tan δw < cot φ`. The rationalized upper root works for
every `0 ≤ δw < π/2`. Both limits include a frictionless wall. Writing `Φ_m` in
terms of `expQuot` handles the logarithmic case `m = 3` throughout the limit.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GranularArching

/-- The extension at zero agrees with the derivative of `1 - exp (-x * H)`. -/
lemma continuous_expQuot (H : ℝ) : Continuous (fun x => expQuot x H) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds, show expQuot 0 H = H by simp [expQuot]]
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * H)) H 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).neg.mul_const H).exp.const_sub (1 : ℝ))
    have hl : Tendsto (fun t : ℝ => (1 - Real.exp (-t * H)) / t) (𝓝[≠] 0) (𝓝 H) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (show t ≠ 0 from ht)).symm
  · have hc : ContinuousAt (fun t : ℝ => (1 - Real.exp (-t * H)) / t) x :=
      ContinuousAt.div (by fun_prop) continuousAt_id hx
    apply hc.congr
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (ite_eq_right ht).symm

private lemma expQuot_scale (x H : ℝ) : expQuot x H = H * expQuot (x * H) 1 := by
  by_cases hx : x = 0
  · simp [expQuot, hx]
  by_cases hH : H = 0
  · simp [expQuot, hH]
  simp only [expQuot, ite_eq_right hx, ite_eq_right (mul_ne_zero hx hH), mul_one, neg_mul]
  field_simp

/-- The logarithmic branch is exactly the zero-rate branch of `expQuot`. -/
lemma Phi_m_eq_expQuot (m : ℝ) {u : ℝ} (hu : 0 < u) :
    Phi_m m u = expQuot (m - 3) (-Real.log u) := by
  simp only [Phi_m, expQuot, sub_eq_zero, one_div, Real.log_inv, Real.rpow_def_of_pos hu,
    neg_mul_neg, mul_comm (m - 3)]

private lemma tan_pos_near_zero : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < Real.tan α := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with α hα
  exact tan_pos_of_mem_Ioo hα

private lemma tan_continuousAt_zero : ContinuousAt Real.tan 0 :=
  Real.continuousAt_tan.mpr (by simp)

/-- The two hopper factors have cylindrical limits for every finite limit of
`M α * tan α`, including zero. No separation of `M α` from `3` is required. -/
lemma tendsto_hopper_cylindrical_factors_full {M : ℝ → ℝ} {L R H : ℝ}
    (hR : 0 < R) (hH : 0 < H)
    (hM : Tendsto (fun α => M α * Real.tan α) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun α => (R / (R + H * Real.tan α)) ^ (M α))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(L / R) * H))) ∧
    Tendsto (fun α => (Real.pi * R ^ 3 / Real.tan α) *
        Phi_m (M α) (R / (R + H * Real.tan α)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R ^ 2 * expQuot (L / R) H)) := by
  let u := fun α => R / (R + H * Real.tan α)
  let s := fun α => -Real.log (u α) / Real.tan α
  have hu (α : ℝ) (ht : 0 < Real.tan α) : 0 < u α := by unfold u; positivity
  have ht : Tendsto Real.tan (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tan_continuousAt_zero.tendsto.mono_left nhdsWithin_le_nhds
  have hs : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 (H / R)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 + (H / R) * t)) (H / R) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (H / R)).const_add (1 : ℝ)
      simpa using h.log (by simp)
    have hlog : Tendsto (fun t : ℝ => Real.log (1 + (H / R) * t) / t)
        (𝓝[≠] 0) (𝓝 (H / R)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
    have ht' : Tendsto Real.tan (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.tan ht
        (tan_pos_near_zero.mono fun _ h => h.ne')
    refine (hlog.comp ht').congr' (Eventually.of_forall fun α => ?_)
    dsimp [s, u]
    rw [← Real.log_inv, inv_div]
    congr 2
    field_simp
  have hcancel (α x : ℝ) (htα : 0 < Real.tan α) :
      x * Real.tan α * s α = x * -Real.log (u α) := by
    dsimp [s]
    field_simp
  have hrate : L * (H / R) = L / R * H := by ring
  constructor
  · have hp := Real.continuous_exp.continuousAt.tendsto.comp (hM.mul hs).neg
    rw [hrate, ← neg_mul] at hp
    refine hp.congr' ?_
    filter_upwards [tan_pos_near_zero] with α htα
    change Real.exp (-(M α * Real.tan α * s α)) = (u α) ^ (M α)
    rw [hcancel α _ htα, Real.rpow_def_of_pos (hu α htα), mul_neg, neg_neg, mul_comm]
  · have hshift : Tendsto (fun α => (M α - 3) * Real.tan α)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      simpa only [sub_mul, mul_zero, sub_zero] using hM.sub (ht.const_mul 3)
    have he := (continuous_expQuot 1).continuousAt.tendsto.comp (hshift.mul hs)
    have hw := (hs.mul he).const_mul (Real.pi * R ^ 3)
    have hlim : Real.pi * R ^ 3 * (H / R * expQuot (L * (H / R)) 1) =
        Real.pi * R ^ 2 * expQuot (L / R) H := by
      rw [hrate, expQuot_scale (L / R) H]
      field_simp
    rw [hlim] at hw
    refine hw.congr' ?_
    filter_upwards [tan_pos_near_zero] with α htα
    change Real.pi * R ^ 3 * (s α * expQuot ((M α - 3) * Real.tan α * s α) 1) =
      Real.pi * R ^ 3 / Real.tan α * Phi_m (M α) (u α)
    rw [hcancel α _ htα, Phi_m_eq_expQuot _ (hu α htα),
      expQuot_scale (M α - 3) (-Real.log (u α))]
    dsimp [s]
    ring

private lemma continuousAt_muHop_zero {δw : ℝ} (hδw : 0 ≤ δw ∧ δw < Real.pi / 2) :
    ContinuousAt (fun α => muHop α δw) 0 := by
  have hcos : 0 < Real.cos δw :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδw.1], hδw.2⟩
  have ht : ContinuousAt Real.tan (0 + δw) :=
    Real.continuousAt_tan.mpr (by simpa using hcos.ne')
  exact ContinuousAt.comp (f := fun α => α + δw) (g := Real.tan) ht
    (continuousAt_id.add continuousAt_const)

lemma tendsto_muHop_zero {δw : ℝ} (hδw : 0 ≤ δw ∧ δw < Real.pi / 2) :
    Tendsto (fun α => muHop α δw) (𝓝[>] (0 : ℝ)) (𝓝 (Real.tan δw)) := by
  simpa [muHop] using (continuousAt_muHop_zero hδw).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_scaled_hopper_exponent {δw : ℝ} {K : ℝ → ℝ}
    (hδw : 0 ≤ δw ∧ δw < Real.pi / 2) (hK : ContinuousAt K 0) :
    Tendsto (fun α => 2 * muHop α δw * K α / Real.tan α * Real.tan α)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.tan δw * K 0)) := by
  have h := ((tendsto_muHop_zero hδw).const_mul 2).mul
    (hK.tendsto.mono_left nhdsWithin_le_nhds)
  refine h.congr' ?_
  filter_upwards [tan_pos_near_zero] with α ht
  exact (div_mul_cancel₀ _ ht.ne').symm

/-- Scaled lower exponent, including a frictionless wall. -/
lemma tendsto_mHopPlus_mul_tan {φ δw : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hδw : 0 ≤ δw ∧ δw < Real.pi / 2)
    (hμw : Real.tan δw < 1 / Real.tan φ) :
    Tendsto (fun α => mHopPlus φ α δw * Real.tan α)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.tan δw * K_plus φ (Real.tan δw))) := by
  rw [← (theorem_3_4_cylindrical_limit_roots (δw := δw) hφ).1]
  apply tendsto_scaled_hopper_exponent (K := fun α => K_hop_plus φ α δw) hδw
  have hμ := continuousAt_muHop_zero hδw
  have ht := tan_continuousAt_zero
  have hs := sin_pos_of_mem_Ioo hφ
  have hμ0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hδw.1 hδw.2.le
  rw [Real.tan_eq_sin_div_cos φ, one_div_div, lt_div_iff₀ hs] at hμw
  have ha : 0 < Real.cos φ ^ 2 - Real.tan δw ^ 2 * Real.sin φ ^ 2 := by
    rw [← mul_pow]
    exact sub_pos.mpr (pow_lt_pow_left₀ hμw (mul_nonneg hμ0 hs.le) (by decide))
  unfold K_hop_plus
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  simpa [muHop] using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha.ne'

/-- The upper root has positive denominator at zero even when the quadratic
leading coefficient vanishes or changes sign. -/
lemma tendsto_mHopMinus_mul_tan {φ δw : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hδw : 0 ≤ δw ∧ δw < Real.pi / 2) :
    Tendsto (fun α => mHopMinus φ α δw * Real.tan α)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.tan δw * K_minus φ (Real.tan δw))) := by
  rw [← (theorem_3_4_cylindrical_limit_roots (δw := δw) hφ).2]
  apply tendsto_scaled_hopper_exponent (K := fun α => K_hop_minus φ α δw) hδw
  have hμ := continuousAt_muHop_zero hδw
  have ht := tan_continuousAt_zero
  unfold K_hop_minus
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  simp only [Real.tan_zero, mul_zero, zero_mul, add_zero]
  apply ne_of_gt
  exact add_pos_of_pos_of_nonneg (by linarith [sin_lt_one_of_mem_Ioo hφ, sq_nonneg (Real.sin φ)])
    (Real.sqrt_nonneg _)

/-- **Theorem 3(4)(a)**. The lower law tends to the cylinder for
`0 ≤ tan δw < cot φ`. -/
theorem theorem_3_4_cylindrical_limit_lower
    {φ δw R H : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hδw : 0 ≤ δw ∧ δw < Real.pi / 2)
    (hμw : Real.tan δw < 1 / Real.tan φ) (hR : 0 < R) (hH : 0 < H) :
    let μw := Real.tan δw
    let αPlus := 2 * (μw / R) * K_plus φ μw
    Tendsto (fun α => mHopPlus φ α δw * Real.tan α)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * μw * K_plus φ μw)) ∧
    Tendsto (fun α => (R / (R + H * Real.tan α)) ^ (mHopPlus φ α δw))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-αPlus * H))) ∧
    Tendsto (fun α => (Real.pi * R ^ 3 / Real.tan α) *
        Phi_m (mHopPlus φ α δw) (R / (R + H * Real.tan α)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R ^ 2 * expQuot αPlus H)) := by
  intro μw αPlus
  have hM := tendsto_mHopPlus_mul_tan hφ hδw hμw
  refine ⟨hM, ?_⟩
  have hrate : αPlus = 2 * μw * K_plus φ μw / R := by unfold αPlus; ring
  rw [hrate]
  exact tendsto_hopper_cylindrical_factors_full hR hH hM

/-- **Theorem 3(4)(b)**. The upper law tends to the cylinder for every wall
angle in `[0, π/2)`, including `tan δw ≥ cot φ`. -/
theorem theorem_3_4_cylindrical_limit_upper
    {φ δw R H : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hδw : 0 ≤ δw ∧ δw < Real.pi / 2)
    (hR : 0 < R) (hH : 0 < H) :
    let μw := Real.tan δw
    let αMinus := 2 * (μw / R) * K_minus φ μw
    Tendsto (fun α => mHopMinus φ α δw * Real.tan α)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * μw * K_minus φ μw)) ∧
    Tendsto (fun α => (R / (R + H * Real.tan α)) ^ (mHopMinus φ α δw))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-αMinus * H))) ∧
    Tendsto (fun α => (Real.pi * R ^ 3 / Real.tan α) *
        Phi_m (mHopMinus φ α δw) (R / (R + H * Real.tan α)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R ^ 2 * expQuot αMinus H)) := by
  intro μw αMinus
  have hM := tendsto_mHopMinus_mul_tan hφ hδw
  refine ⟨hM, ?_⟩
  have hrate : αMinus = 2 * μw * K_minus φ μw / R := by unfold αMinus; ring
  rw [hrate]
  exact tendsto_hopper_cylindrical_factors_full hR hH hM

/-- The top radius and the coefficient of the outlet moment converge. The
upper angle conditions hold eventually, as does the lower cutoff whenever
the limiting wall coefficient is strictly below it. -/
theorem theorem_3_4_cylindrical_limit_geometry
    {φ δw R H : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hδw : 0 ≤ δw ∧ δw < Real.pi / 2)
    (hR : 0 < R) (hH : 0 < H) :
    Tendsto (fun α => R + H * Real.tan α) (𝓝[>] (0 : ℝ)) (𝓝 R) ∧
    Tendsto (fun α => muHop α δw / R) (𝓝[>] (0 : ℝ)) (𝓝 (Real.tan δw / R)) ∧
    (∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioo 0 (Real.pi / 2) ∧
      α + δw ∈ Ioo 0 (Real.pi / 2) ∧ R / (R + H * Real.tan α) ∈ Ioo (0 : ℝ) 1 ∧
      1 / Real.cos α < 2 / Real.sin φ - 1) ∧
    (Real.tan δw < 1 / Real.tan φ →
      ∀ᶠ α in 𝓝[>] (0 : ℝ), muHop α δw < 1 / Real.tan φ) := by
  have hμ := tendsto_muHop_zero hδw
  refine ⟨?_, hμ.div_const R, ?_, fun h => hμ.eventually (Iio_mem_nhds h)⟩
  · have hc : ContinuousAt (fun α => R + H * Real.tan α) 0 :=
      continuousAt_const.add (continuousAt_const.mul tan_continuousAt_zero)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hsec : Tendsto (fun α => 1 / Real.cos α) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun α => 1 / Real.cos α) 0 :=
        continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hbound : 1 < 2 / Real.sin φ - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (sin_pos_of_mem_Ioo hφ)]
      linarith [sin_lt_one_of_mem_Ioo hφ]
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hδw.2), hsec.eventually (Iio_mem_nhds hbound)]
      with α hα hsecα
    have hsum := (lt_sub_iff_add_lt.mp hα.2)
    have ha : α ∈ Ioo 0 (Real.pi / 2) := ⟨hα.1, by linarith [hδw.1]⟩
    have ht := tan_pos_of_mem_Ioo ha
    have hden : R < R + H * Real.tan α := lt_add_of_pos_right R (mul_pos hH ht)
    exact ⟨ha, ⟨add_pos_of_pos_of_nonneg hα.1 hδw.1, hsum⟩,
      ⟨div_pos hR (hR.trans hden), (div_lt_one (hR.trans hden)).mpr hden⟩, hsecα⟩

/-- **Theorem 3(4), frictionless wall**. For either sign, the scaled exponent
vanishes, the surcharge is transmitted in full, and the self-weight is that
of the whole cylinder. -/
theorem theorem_3_4_cylindrical_limit_zero
    {φ δw R H : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hδw : 0 ≤ δw ∧ δw < Real.pi / 2)
    (hμw : Real.tan δw = 0) (hR : 0 < R) (hH : 0 < H) :
    let limits := fun M : ℝ → ℝ =>
      Tendsto (fun α => M α * Real.tan α) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun α => (R / (R + H * Real.tan α)) ^ (M α)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun α => (Real.pi * R ^ 3 / Real.tan α) *
          Phi_m (M α) (R / (R + H * Real.tan α)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R ^ 2 * H)) ∧
      ∀ Q0 ρ g : ℝ, Tendsto (fun α => (R / (R + H * Real.tan α)) ^ (M α) * Q0 +
          (ρ * g * Real.pi * R ^ 3 / Real.tan α) * Phi_m (M α) (R / (R + H * Real.tan α)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Q0 + ρ * g * Real.pi * R ^ 2 * H))
    limits (fun α => mHopPlus φ α δw) ∧ limits (fun α => mHopMinus φ α δw) := by
  intro limits
  have hz (M : ℝ → ℝ)
      (hM : Tendsto (fun α => M α * Real.tan α) (𝓝[>] (0 : ℝ)) (𝓝 0)) : limits M := by
    obtain ⟨hp, hw⟩ := tendsto_hopper_cylindrical_factors_full hR hH hM
    simp [expQuot] at hp hw
    refine ⟨hM, hp, hw, fun Q0 ρ g => ?_⟩
    simpa only [one_mul, mul_div_assoc, mul_assoc] using
      (hp.mul_const Q0).add (hw.const_mul (ρ * g))
  have hcut : Real.tan δw < 1 / Real.tan φ := by
    rw [hμw]
    exact one_div_pos.mpr (tan_pos_of_mem_Ioo hφ)
  constructor
  · apply hz
    simpa [hμw] using tendsto_mHopPlus_mul_tan hφ hδw hcut
  · apply hz
    simpa [hμw] using tendsto_mHopMinus_mul_tan hφ hδw

end GranularArching
