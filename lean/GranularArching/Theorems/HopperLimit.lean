-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.Hopper

/-!
# Theorem 3(4): Full Continuous Cylindrical Limit (`α → 0⁺`)

Proves that as the hopper half-angle `α → 0⁺` at fixed outlet radius `R₁ > 0` and
fill height `H > 0` (`R₀(α) = R₁ + H tan α`), both the lower (`m_+`) and upper (`m_-`)
hopper power-law screening factors `(R₁ / R₀(α))^m` and `(π R₁³ / tan α) Φ_m(R₁ / R₀(α))`
converge to the exact cylindrical silo exponential factors of Theorems 1(1A) and 2(2A).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GranularArching

/-- General `α → 0⁺` cylindrical limit of the conical hopper power-law factors:
if `M(α) tan α → L > 0` as `α → 0⁺`, then for fixed `R₁ > 0` and `H > 0` with
`R₀(α) = R₁ + H tan α`, `(R₁ / R₀(α))^{M(α)} → exp(-(L / R₁) H)` and
`(π R₁³ / tan α) Φ_{M(α)}(R₁ / R₀(α)) → π R₁² expQuot (L / R₁) H`. -/
lemma tendsto_hopper_cylindrical_factors {M : ℝ → ℝ} {L R1 H : ℝ}
    (hL : 0 < L) (hR1 : 0 < R1) (hH : 0 < H)
    (hM : Tendsto (fun α => M α * Real.tan α) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun α => (R1 / (R1 + H * Real.tan α)) ^ (M α))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(L / R1) * H))) ∧
    Tendsto (fun α => (Real.pi * R1 ^ 3 / Real.tan α) *
        Phi_m (M α) (R1 / (R1 + H * Real.tan α)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R1 ^ 2 * expQuot (L / R1) H)) := by
  have htan0 : Tendsto Real.tan (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
    simpa [Real.tan_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htan_pos_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < Real.tan α := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with α hα
    exact tan_pos_of_mem_Ioo hα
  have hlog_deriv : HasDerivAt (fun t : ℝ => Real.log (1 + (H / R1) * t)) (H / R1) 0 := by
    have hmul : HasDerivAt (fun t : ℝ => (H / R1) * t) (H / R1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (H / R1)
    have h1 : HasDerivAt (fun t : ℝ => 1 + (H / R1) * t) (H / R1) 0 := hmul.const_add (1 : ℝ)
    simpa using h1.log (by norm_num : (1 : ℝ) + (H / R1) * 0 ≠ 0)
  have hlog_slope : Tendsto (fun t : ℝ => Real.log (1 + (H / R1) * t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (H / R1)) := by
    simpa [smul_eq_mul, Real.log_one, sub_zero, div_eq_inv_mul] using hlog_deriv.tendsto_slope_zero
  have htan_nhdsNE : Tendsto Real.tan (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.tan htan0
      (htan_pos_ev.mono fun _ h => ne_of_gt h)
  have hlog_comp : Tendsto (fun α : ℝ => Real.log (1 + (H / R1) * Real.tan α) / Real.tan α)
      (𝓝[>] (0 : ℝ)) (𝓝 (H / R1)) := hlog_slope.comp htan_nhdsNE
  have hexp_lim : Tendsto (fun α => (R1 / (R1 + H * Real.tan α)) ^ (M α))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(L / R1) * H))) := by
    have harg : Tendsto (fun α => -(M α * Real.tan α) * (Real.log (1 + (H / R1) * Real.tan α) / Real.tan α))
        (𝓝[>] (0 : ℝ)) (𝓝 (-(L / R1) * H)) := by
      have hprod := (hM.neg).mul hlog_comp
      have heq : -L * (H / R1) = -(L / R1) * H := by ring
      rwa [heq] at hprod
    have hev : (fun α => Real.exp (-(M α * Real.tan α) * (Real.log (1 + (H / R1) * Real.tan α) / Real.tan α))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun α => (R1 / (R1 + H * Real.tan α)) ^ (M α)) := by
      filter_upwards [htan_pos_ev] with α htan_pos
      have hden_pos : 0 < R1 + H * Real.tan α := by positivity
      have hrat_pos : 0 < R1 / (R1 + H * Real.tan α) := div_pos hR1 hden_pos
      have hrat_eq : R1 / (R1 + H * Real.tan α) = (1 + (H / R1) * Real.tan α)⁻¹ := by
        field_simp [hR1.ne', hden_pos.ne']
      rw [Real.rpow_def_of_pos hrat_pos, hrat_eq, Real.log_inv]
      congr 1
      field_simp [htan_pos.ne']
    exact (Real.continuous_exp.continuousAt.tendsto.comp harg).congr' hev
  refine ⟨hexp_lim, ?_⟩
  have hM_gt3 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 3 < M α := by
    have hMt_gt : ∀ᶠ α in 𝓝[>] (0 : ℝ), L / 2 < M α * Real.tan α :=
      hM.eventually (Ioi_mem_nhds (by linarith))
    have htan_lt : ∀ᶠ α in 𝓝[>] (0 : ℝ), Real.tan α < L / 6 :=
      htan0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [htan_pos_ev, hMt_gt, htan_lt] with α htp h1 h2
    have h3 : 3 * Real.tan α < L / 2 := by linarith
    nlinarith
  have hnum_lim : Tendsto (fun α => Real.pi * R1 ^ 3 *
      (1 - (R1 / (R1 + H * Real.tan α)) ^ (M α) * ((R1 + H * Real.tan α) / R1) ^ 3))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R1 ^ 3 * (1 - Real.exp (-(L / R1) * H) * 1))) := by
    have hrat1 : Tendsto (fun α => ((R1 + H * Real.tan α) / R1) ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun α => (R1 + H * Real.tan α) / R1) (𝓝[>] (0 : ℝ)) (𝓝 ((R1 + H * 0) / R1)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul htan0)).div_const R1
      have h1' : Tendsto (fun α => (R1 + H * Real.tan α) / R1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [hR1.ne'] using h1
      simpa using h1'.pow 3
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hexp_lim.mul hrat1))
  have hden_lim : Tendsto (fun α => M α * Real.tan α - 3 * Real.tan α) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using hM.sub (tendsto_const_nhds.mul htan0)
  have hquot_lim : Tendsto (fun α =>
      (Real.pi * R1 ^ 3 * (1 - (R1 / (R1 + H * Real.tan α)) ^ (M α) * ((R1 + H * Real.tan α) / R1) ^ 3)) /
      (M α * Real.tan α - 3 * Real.tan α))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi * R1 ^ 3 * (1 - Real.exp (-(L / R1) * H) * 1)) / L)) :=
    hnum_lim.div hden_lim hL.ne'
  have htarget_eq : (Real.pi * R1 ^ 3 * (1 - Real.exp (-(L / R1) * H) * 1)) / L =
      Real.pi * R1 ^ 2 * expQuot (L / R1) H := by
    have hLR : L / R1 ≠ 0 := div_ne_zero hL.ne' hR1.ne'
    unfold expQuot
    rw [ite_eq_right_iff.mpr (fun h => (hLR h).elim)]
    field_simp [hL.ne', hR1.ne']
  rw [htarget_eq] at hquot_lim
  refine hquot_lim.congr' ?_
  filter_upwards [htan_pos_ev, hM_gt3] with α htp hM3
  have hden_pos : 0 < R1 + H * Real.tan α := by positivity
  have hrat_pos : 0 < R1 / (R1 + H * Real.tan α) := div_pos hR1 hden_pos
  have hMne3 : M α ≠ 3 := ne_of_gt hM3
  unfold Phi_m
  rw [ite_eq_right_iff.mpr (fun h => (hMne3 h).elim)]
  have hpow : (R1 / (R1 + H * Real.tan α)) ^ (M α - 3) =
      (R1 / (R1 + H * Real.tan α)) ^ (M α) * ((R1 + H * Real.tan α) / R1) ^ 3 := by
    rw [sub_eq_add_neg, Real.rpow_add hrat_pos, Real.rpow_neg hrat_pos.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow, inv_div]
  rw [hpow]
  have hsub_ne : M α - 3 ≠ 0 := sub_ne_zero.mpr hMne3
  have hden_ne : M α * Real.tan α - 3 * Real.tan α ≠ 0 := by
    have : M α * Real.tan α - 3 * Real.tan α = (M α - 3) * Real.tan α := by ring
    rw [this]; exact mul_ne_zero hsub_ne htp.ne'
  field_simp [htp.ne', hsub_ne, hden_ne]

/-- **Theorem 3(4) (Full Continuous Cylindrical Limit as `α → 0⁺`).**
For fixed outlet radius `R₁ > 0`, fill height `H > 0`, `φ ∈ (0, π/2)`, `δ_w ∈ (0, π/2)` with
`μ_w = tan δ_w < cot φ`, as `α → 0⁺` (`R₀(α) = R₁ + H tan α`), both the lower (`m_+`) and
upper (`m_-`) hopper power-law screening factors converge to the exact cylindrical silo
exponential factors of Theorems 1(1A) and 2(2A). -/
theorem theorem_3_4_cylindrical_limit_exp
    {φ δw R1 H : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hδw : 0 < δw ∧ δw < Real.pi / 2)
    (hμw : Real.tan δw < 1 / Real.tan φ)
    (hR1 : 0 < R1) (hH : 0 < H) :
    let μw := Real.tan δw
    let αPlus := 2 * (μw / R1) * K_plus φ μw
    let αMinus := 2 * (μw / R1) * K_minus φ μw
    Tendsto (fun α => (R1 / (R1 + H * Real.tan α)) ^ (mHopPlus φ α δw))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-αPlus * H))) ∧
    Tendsto (fun α => (Real.pi * R1 ^ 3 / Real.tan α) *
        Phi_m (mHopPlus φ α δw) (R1 / (R1 + H * Real.tan α)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R1 ^ 2 * expQuot αPlus H)) ∧
    Tendsto (fun α => (R1 / (R1 + H * Real.tan α)) ^ (mHopMinus φ α δw))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-αMinus * H))) ∧
    Tendsto (fun α => (Real.pi * R1 ^ 3 / Real.tan α) *
        Phi_m (mHopMinus φ α δw) (R1 / (R1 + H * Real.tan α)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * R1 ^ 2 * expQuot αMinus H)) := by
  intro μw αPlus αMinus
  have hs := sin_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hμw_pos : 0 < μw := tan_pos_of_mem_Ioo hδw
  have hcosδ : Real.cos (0 + δw) ≠ 0 := by rw [zero_add]; exact (cos_pos_of_mem_Ioo hδw).ne'
  have htan_cont : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
  have hμh_cont : ContinuousAt (fun α => muHop α δw) 0 := by
    unfold muHop
    have hadd : ContinuousAt (fun α : ℝ => α + δw) 0 := continuousAt_id.add continuousAt_const
    have htan_at : ContinuousAt Real.tan ((fun α : ℝ => α + δw) 0) := Real.continuousAt_tan.mpr hcosδ
    exact ContinuousAt.comp (f := fun α : ℝ => α + δw) (g := Real.tan) htan_at hadd
  have ha_pos : 0 < Real.cos φ ^ 2 - μw ^ 2 * Real.sin φ ^ 2 := by
    have h1 : μw * Real.sin φ < Real.cos φ := by
      have htan : Real.tan φ = Real.sin φ / Real.cos φ := Real.tan_eq_sin_div_cos φ
      rw [htan, one_div_div] at hμw
      exact (lt_div_iff₀ hs).mp hμw
    have hnn : 0 ≤ μw * Real.sin φ := mul_nonneg hμw_pos.le hs.le
    nlinarith
  have ha_c : ContinuousAt (fun α => Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) 0 :=
    continuousAt_const.sub ((hμh_cont.pow 2).mul continuousAt_const)
  have hKp_cont : ContinuousAt (fun α => K_hop_plus φ α δw) 0 := by
    unfold K_hop_plus
    have hb_c : ContinuousAt (fun α => 2 + Real.sin φ + Real.sin φ ^ 2 +
        muHop α δw * Real.tan α * Real.sin φ ^ 2) 0 :=
      continuousAt_const.add (((hμh_cont.mul htan_cont).mul continuousAt_const))
    have hc_c : ContinuousAt (fun α => 1 + Real.sin φ -
        (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2) 0 :=
      continuousAt_const.sub ((continuousAt_const.mul (htan_cont.pow 2)).mul continuousAt_const)
    have hdisc_c : ContinuousAt (fun α =>
        (2 + Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) ^ 2 -
        4 * (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) *
          (1 + Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2)) 0 :=
      (hb_c.pow 2).sub (((continuousAt_const (y := (4 : ℝ))).mul ha_c).mul hc_c)
    have hnum_c := hb_c.add (Real.continuous_sqrt.continuousAt.comp hdisc_c)
    have hden_ne : 2 * (Real.cos φ ^ 2 - muHop 0 δw ^ 2 * Real.sin φ ^ 2) ≠ 0 := by
      have : muHop 0 δw = μw := by unfold muHop; simp [μw]
      rw [this]; linarith
    exact hnum_c.div ((continuousAt_const (y := (2 : ℝ))).mul ha_c) hden_ne
  have hKm_cont : ContinuousAt (fun α => K_hop_minus φ α δw) 0 := by
    unfold K_hop_minus
    have hb_c : ContinuousAt (fun α => 2 - Real.sin φ + Real.sin φ ^ 2 +
        muHop α δw * Real.tan α * Real.sin φ ^ 2) 0 :=
      continuousAt_const.add (((hμh_cont.mul htan_cont).mul continuousAt_const))
    have hc_c : ContinuousAt (fun α => 1 - Real.sin φ -
        (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2) 0 :=
      continuousAt_const.sub ((continuousAt_const.mul (htan_cont.pow 2)).mul continuousAt_const)
    have hdisc_c : ContinuousAt (fun α =>
        (2 - Real.sin φ + Real.sin φ ^ 2 + muHop α δw * Real.tan α * Real.sin φ ^ 2) ^ 2 -
        4 * (Real.cos φ ^ 2 - muHop α δw ^ 2 * Real.sin φ ^ 2) *
          (1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan α ^ 2 * Real.sin φ ^ 2)) 0 :=
      (hb_c.pow 2).sub (((continuousAt_const (y := (4 : ℝ))).mul ha_c).mul hc_c)
    have hden_c := hb_c.add (Real.continuous_sqrt.continuousAt.comp hdisc_c)
    have hden_ne : (2 - Real.sin φ + Real.sin φ ^ 2 + muHop 0 δw * Real.tan 0 * Real.sin φ ^ 2) +
        Real.sqrt ((2 - Real.sin φ + Real.sin φ ^ 2 + muHop 0 δw * Real.tan 0 * Real.sin φ ^ 2) ^ 2 -
          4 * (Real.cos φ ^ 2 - muHop 0 δw ^ 2 * Real.sin φ ^ 2) *
            (1 - Real.sin φ - (1 / 4 : ℝ) * Real.tan 0 ^ 2 * Real.sin φ ^ 2)) ≠ 0 := by
      have hs1 : Real.sin φ < 1 := by
        have := Real.sin_sq_add_cos_sq φ; nlinarith [sq_pos_of_pos hc]
      simp only [Real.tan_zero, mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
      have hsq_nn : 0 ≤ Real.sqrt ((2 - Real.sin φ + Real.sin φ ^ 2) ^ 2 -
          4 * (Real.cos φ ^ 2 - muHop 0 δw ^ 2 * Real.sin φ ^ 2) * (1 - Real.sin φ)) :=
        Real.sqrt_nonneg _
      linarith [sq_nonneg (Real.sin φ)]
    exact ((continuousAt_const (y := (2 : ℝ))).mul hc_c).div hden_c hden_ne
  have htan_pos_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < Real.tan α := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with α hα
    exact tan_pos_of_mem_Ioo hα
  have hroots := theorem_3_4_cylindrical_limit_roots (δw := δw) hφ
  have hMp_lim : Tendsto (fun α => mHopPlus φ α δw * Real.tan α) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * μw * K_plus φ μw)) := by
    have hcont : Tendsto (fun α => 2 * muHop α δw * K_hop_plus φ α δw) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * muHop 0 δw * K_hop_plus φ 0 δw)) :=
      (((continuousAt_const (y := (2 : ℝ))).mul hμh_cont).mul hKp_cont).tendsto.mono_left
        nhdsWithin_le_nhds
    have hval : 2 * muHop 0 δw * K_hop_plus φ 0 δw = 2 * μw * K_plus φ μw := by
      rw [hroots.1]; unfold muHop; simp [μw]
    rw [hval] at hcont
    refine hcont.congr' ?_
    filter_upwards [htan_pos_ev] with α htp
    unfold mHopPlus
    field_simp [htp.ne']
  have hMm_lim : Tendsto (fun α => mHopMinus φ α δw * Real.tan α) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * μw * K_minus φ μw)) := by
    have hcont : Tendsto (fun α => 2 * muHop α δw * K_hop_minus φ α δw) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * muHop 0 δw * K_hop_minus φ 0 δw)) :=
      (((continuousAt_const (y := (2 : ℝ))).mul hμh_cont).mul hKm_cont).tendsto.mono_left
        nhdsWithin_le_nhds
    have hval : 2 * muHop 0 δw * K_hop_minus φ 0 δw = 2 * μw * K_minus φ μw := by
      rw [hroots.2]; unfold muHop; simp [μw]
    rw [hval] at hcont
    refine hcont.congr' ?_
    filter_upwards [htan_pos_ev] with α htp
    unfold mHopMinus
    field_simp [htp.ne']
  have hLp_pos : 0 < 2 * μw * K_plus φ μw := by
    have := K_plus_pos hφ hμw_pos.le hμw; positivity
  have hLm_pos : 0 < 2 * μw * K_minus φ μw := by
    have := K_minus_pos (η := μw) hφ; positivity
  have hp := tendsto_hopper_cylindrical_factors hLp_pos hR1 hH hMp_lim
  have hm := tendsto_hopper_cylindrical_factors hLm_pos hR1 hH hMm_lim
  have hαp : (2 * μw * K_plus φ μw) / R1 = αPlus := by dsimp [αPlus]; ring
  have hαm : (2 * μw * K_minus φ μw) / R1 = αMinus := by dsimp [αMinus]; ring
  rw [hαp] at hp
  rw [hαm] at hm
  exact ⟨hp.1, hp.2, hm.1, hm.2⟩

end GranularArching
