-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.CalculusHelpers
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exact 3D Fubini Volume & Power-Law Integrals (`VolumeHelpers.lean`)

Proves the three 3D domain integrals directly from Mathlib's Fubini theorem
(`MeasureTheory.volume_preserving_piFinSuccAbove`) and ball volume formula
(`EuclideanSpace.volume_ball_fin_two`), removing every volume-integration hypothesis from
Theorems 1A, 1B, 2A, 2B, 3(1), 3(2), 3(3), and 5A:
1. `integral_siloDomain_exp` / `integral_siloDomain_exp_neg`: exact exponential integrals
   on any measurable cylinder `siloDomain D H`.
2. `volume_real_eikonalSolid`: exact Fubini volume `|K_E| = ∫_D h_E(p) dA` of the
   eikonal roof solid `eikonalSolid D H φ`.
3. `volume_disk2` and `integral_hopperDomain_rpow`: exact area `|disk2 R| = π R²` and
   exact power-law integral `∫_Ω (Z₀ - z)^{-m} dV` on the converging circular hopper.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace GranularArching

private lemma insertNth_two_apply (z : ℝ) (p : Vec2) :
    Fin.insertNth (2 : Fin 3) z p = mkVec3 p z := by
  ext i; fin_cases i <;> rfl

private lemma piFinSuccAbove_symm_two (z : ℝ) (p : Vec2) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm (z, p) = mkVec3 p z := by
  change Fin.insertNth (2 : Fin 3) z p = mkVec3 p z
  exact insertNth_two_apply z p

private lemma horiz_mkVec3 (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i; fin_cases i <;> simp [horiz, mkVec3]

/-- Exact Fubini evaluation of `∫_{D × (0, H)} e^{α z} dV = |D| (e^{α H} - 1)/α` for any
measurable cross-section `D` of finite area and `H ≥ 0`. -/
lemma integral_siloDomain_exp {D : Set Vec2} {H : ℝ} (hH : 0 ≤ H)
    (_hD_meas : MeasurableSet D) (_hD_fin : volume D ≠ ⊤) (α : ℝ) :
    ∫ x in siloDomain D H, Real.exp (α * x 2) = volume.real D * expQuotPos α H := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  have hpre : e.symm ⁻¹' siloDomain D H = Ioo (0 : ℝ) H ×ˢ D := by
    ext ⟨z, p⟩
    change mkVec3 p z ∈ siloDomain D H ↔ z ∈ Ioo (0 : ℝ) H ∧ p ∈ D
    simp only [siloDomain, Set.mem_ofPred_eq, horiz_mkVec3, Set.mem_Ioo]
    have h2 : mkVec3 p z 2 = z := rfl
    rw [h2]
    tauto
  have hchg : ∫ x in siloDomain D H, Real.exp (α * x 2) =
      ∫ zp in (Ioo (0 : ℝ) H ×ˢ D), Real.exp (α * zp.1) ∂(volume.prod volume) := by
    have h := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun x : Vec3 => Real.exp (α * x 2)) (siloDomain D H)
    rw [hpre] at h
    have heq : (fun zp : ℝ × Vec2 => Real.exp (α * e.symm zp 2)) = fun zp => Real.exp (α * zp.1) := by
      ext ⟨z, p⟩; simp [e, piFinSuccAbove_symm_two, mkVec3]
    rw [heq] at h
    exact h.symm
  rw [hchg]
  have hprod := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec2))
    (f := fun z : ℝ => Real.exp (α * z)) (g := fun _ : Vec2 => (1 : ℝ)) (Ioo (0 : ℝ) H) D
  have h1 : (∫ zp in (Ioo (0 : ℝ) H ×ˢ D), Real.exp (α * zp.1) ∂(volume.prod volume)) =
      (∫ z in Ioo (0 : ℝ) H, Real.exp (α * z)) * (∫ _ in D, (1 : ℝ)) := by
    simpa using hprod
  rw [h1, integral_exp_Ioo α H hH, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, mul_comm]

/-- Exact Fubini evaluation of `∫_{D × (0, H)} e^{-α z} dV = |D| (1 - e^{-α H})/α`. -/
lemma integral_siloDomain_exp_neg {D : Set Vec2} {H : ℝ} (hH : 0 ≤ H)
    (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤) (α : ℝ) :
    ∫ x in siloDomain D H, Real.exp (-α * x 2) = volume.real D * expQuot α H := by
  have h := integral_siloDomain_exp hH hD_meas hD_fin (-α)
  have heq : expQuotPos (-α) H = expQuot α H := by
    rw [← integral_exp_Ioo (-α) H hH, ← integral_exp_neg_Ioo α H hH]
  rwa [heq] at h

/-- Exact Fubini volume of the eikonal solid `|K_E| = ∫_D h_E(p) dA` for any measurable
cross-section `D` of finite area, `H ≥ 0`, and `φ ∈ (0, π/2)`. -/
lemma volume_real_eikonalSolid {D : Set Vec2} {H φ : ℝ}
    (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hD_meas : MeasurableSet D) (_hD_fin : volume D ≠ ⊤) :
    volume.real (eikonalSolid D H φ) = ∫ p in D, eikonalHeight D H φ p := by
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  let S : Set (ℝ × Vec2) := e.symm ⁻¹' eikonalSolid D H φ
  have hS_eq : S = {zp : ℝ × Vec2 | zp.2 ∈ D ∧ H - eikonalHeight D H φ zp.2 < zp.1 ∧ zp.1 < H} := by
    ext ⟨z, p⟩
    change mkVec3 p z ∈ eikonalSolid D H φ ↔ p ∈ D ∧ H - eikonalHeight D H φ p < z ∧ z < H
    simp only [eikonalSolid, Set.mem_ofPred_eq, horiz_mkVec3]
    rfl
  have hh_cont : Continuous (eikonalHeight D H φ) :=
    continuous_const.min (((Metric.continuous_infDist_pt _).comp
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))).div_const (Real.tan φ))
  have hh_meas : Measurable (eikonalHeight D H φ) := hh_cont.measurable
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    have h1 : MeasurableSet {zp : ℝ × Vec2 | zp.2 ∈ D} := hD_meas.preimage measurable_snd
    have h2 : MeasurableSet {zp : ℝ × Vec2 | H - eikonalHeight D H φ zp.2 < zp.1} :=
      measurableSet_lt (measurable_const.sub (hh_meas.comp measurable_snd)) measurable_fst
    have h3 : MeasurableSet {zp : ℝ × Vec2 | zp.1 < H} :=
      measurableSet_lt measurable_fst measurable_const
    exact h1.inter (h2.inter h3)
  have hvol_eq : volume (eikonalSolid D H φ) = (volume.prod volume) S := by
    rw [← hmp.measure_preimage_emb e.symm.measurableEmbedding (eikonalSolid D H φ)]
  rw [Measure.real, hvol_eq, Measure.prod_apply_symm hS_meas]
  have hslice : ∀ p : Vec2,
      volume ((fun z : ℝ => (z, p)) ⁻¹' S) =
        D.indicator (fun q => ENNReal.ofReal (eikonalHeight D H φ q)) p := by
    intro p
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp]
      have hset : (fun z : ℝ => (z, p)) ⁻¹' S = Ioo (H - eikonalHeight D H φ p) H := by
        ext z; simp [hS_eq, hp]
      rw [hset, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hp]
      have hset : (fun z : ℝ => (z, p)) ⁻¹' S = ∅ := by
        ext z; simp [hS_eq, hp]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [MeasureTheory.lintegral_indicator hD_meas]
  have hh_nn : ∀ p : Vec2, 0 ≤ eikonalHeight D H φ p := fun p =>
    le_min hH (div_nonneg Metric.infDist_nonneg htan.le)
  rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hh_nn) hh_meas.aestronglyMeasurable]

/-- Exact 2D Lebesgue area of the open disk `disk2 R = {p : |p|² < R²}` is `π R²` for `R ≥ 0`. -/
lemma volume_disk2 {R : ℝ} (hR : 0 ≤ R) :
    volume (disk2 R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (WithLp.toLp 2 : Vec2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R = disk2 R := by
    ext p
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, disk2, Set.mem_ofPred_eq]
    have hnorm : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = vec2NormSq p := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [vec2NormSq, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq]
    constructor
    · intro h
      rw [← hnorm]
      exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    · intro h
      have h2 : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < R ^ 2 := by rwa [hnorm]
      nlinarith [norm_nonneg (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))]
  have hvol : volume (disk2 R) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    rw [← hpre, hmp.measure_preimage (MeasurableSet.nullMeasurableSet Metric.isOpen_ball.measurableSet)]
  rw [hvol, EuclideanSpace.volume_ball_fin_two]
  rw [ENNReal.ofReal_mul (Real.pi_pos.le), ENNReal.ofReal_pow hR, mul_comm]

/-- Exact Fubini evaluation of `∫_{hopperDomain Z0 H α} (Z₀ - z)^{-m} dV` for `0 < H < Z₀`
and `0 < α < π/2`. -/
lemma integral_hopperDomain_rpow {Z0 H α : ℝ} (hH : 0 < H) (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) (m : ℝ) :
    ∫ x in hopperDomain Z0 H α, (Z0 - x 2) ^ (-m) =
      (Z0 - H) ^ (-m) * (Real.pi * hopperRadius Z0 α H ^ 3 / Real.tan α) *
        Phi_m m (hopperRadius Z0 α H / hopperRadius Z0 α 0) := by
  have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  have hs1 : 0 < Z0 - H := sub_pos.mpr hHZ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  let S : Set (ℝ × Vec2) := e.symm ⁻¹' hopperDomain Z0 H α
  have hS_eq : S = {zp : ℝ × Vec2 | zp.1 ∈ Ioo (0 : ℝ) H ∧ zp.2 ∈ disk2 (hopperRadius Z0 α zp.1)} := by
    ext ⟨z, p⟩
    change mkVec3 p z ∈ hopperDomain Z0 H α ↔ z ∈ Ioo (0 : ℝ) H ∧ p ∈ disk2 (hopperRadius Z0 α z)
    simp only [hopperDomain, disk2, Set.mem_ofPred_eq, horiz_mkVec3, Set.mem_Ioo]
    have h2 : mkVec3 p z 2 = z := rfl
    rw [h2]
    tauto
  have hchg : ∫ x in hopperDomain Z0 H α, (Z0 - x 2) ^ (-m) =
      ∫ zp in S, (Z0 - zp.1) ^ (-m) ∂(volume.prod volume) := by
    have h := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun x : Vec3 => (Z0 - x 2) ^ (-m)) (hopperDomain Z0 H α)
    have heq : (fun zp : ℝ × Vec2 => (Z0 - e.symm zp 2) ^ (-m)) = fun zp => (Z0 - zp.1) ^ (-m) := by
      ext ⟨z, p⟩; simp [e, piFinSuccAbove_symm_two, mkVec3]
    rw [heq] at h
    exact h.symm
  rw [hchg]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    have h1 : MeasurableSet {zp : ℝ × Vec2 | zp.1 ∈ Ioo (0 : ℝ) H} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : Measurable (fun zp : ℝ × Vec2 => vec2NormSq zp.2) := by
      have hfn : (fun zp : ℝ × Vec2 => vec2NormSq zp.2) =
          fun zp => zp.2 0 * zp.2 0 + zp.2 1 * zp.2 1 := by
        ext zp; simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
      rw [hfn]
      exact (((measurable_pi_apply 0).comp measurable_snd).mul
        ((measurable_pi_apply 0).comp measurable_snd)).add
        (((measurable_pi_apply 1).comp measurable_snd).mul
        ((measurable_pi_apply 1).comp measurable_snd))
    have h3 : Measurable (fun zp : ℝ × Vec2 => (hopperRadius Z0 α zp.1) ^ 2) :=
      (((measurable_const.sub measurable_fst).mul measurable_const).pow_const 2)
    exact h1.inter (measurableSet_lt h2 h3)
  have hf_meas : Measurable (fun zp : ℝ × Vec2 => (Z0 - zp.1) ^ (-m)) :=
    (measurable_const.sub measurable_fst).pow_const (-m)
  have hf_nn : ∀ᵐ zp ∂(volume.prod volume).restrict S, 0 ≤ (Z0 - zp.1) ^ (-m) := by
    filter_upwards [ae_restrict_mem hS_meas] with zp hzp
    rw [hS_eq] at hzp
    exact Real.rpow_nonneg (by linarith [hzp.1.2]) _
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable,
    ← MeasureTheory.lintegral_indicator hS_meas, MeasureTheory.lintegral_prod]
  · have hinner : ∀ z : ℝ,
        ∫⁻ p : Vec2, S.indicator (fun zp : ℝ × Vec2 => ENNReal.ofReal ((Z0 - zp.1) ^ (-m))) (z, p) =
          (Ioo (0 : ℝ) H).indicator
            (fun z => ENNReal.ofReal ((Z0 - z) ^ (-m) * (Real.pi * hopperRadius Z0 α z ^ 2))) z := by
      intro z
      by_cases hz : z ∈ Ioo (0 : ℝ) H
      · rw [Set.indicator_of_mem hz]
        have hind : (fun p : Vec2 =>
            S.indicator (fun zp : ℝ × Vec2 => ENNReal.ofReal ((Z0 - zp.1) ^ (-m))) (z, p)) =
            (disk2 (hopperRadius Z0 α z)).indicator (fun _ => ENNReal.ofReal ((Z0 - z) ^ (-m))) := by
          ext p
          by_cases hp : p ∈ disk2 (hopperRadius Z0 α z)
          · have hmem : (z, p) ∈ S := by rw [hS_eq]; exact ⟨hz, hp⟩
            simp [hmem, hp]
          · have hmem : (z, p) ∉ S := by rw [hS_eq]; intro h; exact hp h.2
            simp [hmem, hp]
        have hdisk_meas : MeasurableSet (disk2 (hopperRadius Z0 α z)) := by
          have hfn : (fun p : Vec2 => vec2NormSq p) = fun p => p 0 * p 0 + p 1 * p 1 := by
            ext p; simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
          have hmeas_v : Measurable (fun p : Vec2 => vec2NormSq p) := by
            rw [hfn]
            exact ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).add
              ((measurable_pi_apply 1).mul (measurable_pi_apply 1))
          exact measurableSet_lt hmeas_v measurable_const
        have hRnn : 0 ≤ hopperRadius Z0 α z :=
          mul_nonneg (by linarith [hz.2]) htan.le
        rw [hind, MeasureTheory.lintegral_indicator hdisk_meas,
          MeasureTheory.setLIntegral_const,
          volume_disk2 hRnn,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hz.2]) _)]
      · rw [Set.indicator_of_notMem hz]
        have hind : ∀ p : Vec2,
            S.indicator (fun zp : ℝ × Vec2 => ENNReal.ofReal ((Z0 - zp.1) ^ (-m))) (z, p) = 0 := by
          intro p
          have hmem : (z, p) ∉ S := by rw [hS_eq]; intro h; exact hz h.1
          simp [hmem]
        simp_rw [hind]
        simp
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
    have hmeas1 : Measurable (fun z : ℝ => (Z0 - z) ^ (-m) * (Real.pi * hopperRadius Z0 α z ^ 2)) :=
      ((measurable_const.sub measurable_id).pow_const (-m)).mul
        (measurable_const.mul (((measurable_const.sub measurable_id).mul measurable_const).pow_const 2))
    have hnn1 : ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) H),
        0 ≤ (Z0 - z) ^ (-m) * (Real.pi * hopperRadius Z0 α z ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hz.2]) _) (by positivity)
    rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn1 hmeas1.aestronglyMeasurable]
    have hcongr : ∀ z ∈ Ioo (0 : ℝ) H,
        (Z0 - z) ^ (-m) * (Real.pi * hopperRadius Z0 α z ^ 2) =
          (Real.pi * Real.tan α ^ 2) * (Z0 - z) ^ (2 - m) := by
      intro z hz
      have hsz : 0 < Z0 - z := by linarith [hz.2]
      unfold hopperRadius
      have hpow : (Z0 - z) ^ (-m) * (Z0 - z) ^ 2 = (Z0 - z) ^ (2 - m) := by
        rw [← Real.rpow_natCast (Z0 - z) 2, ← Real.rpow_add hsz]
        congr 1; push_cast; ring
      calc (Z0 - z) ^ (-m) * (Real.pi * ((Z0 - z) * Real.tan α) ^ 2)
          = (Real.pi * Real.tan α ^ 2) * ((Z0 - z) ^ (-m) * (Z0 - z) ^ 2) := by ring
        _ = (Real.pi * Real.tan α ^ 2) * (Z0 - z) ^ (2 - m) := by rw [hpow]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.integral_const_mul]
    have hsub : ∫ z in Ioo (0 : ℝ) H, (Z0 - z) ^ (2 - m) =
        ∫ s in Ioo (Z0 - H) Z0, s ^ (2 - m) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hH.le,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (show Z0 - H ≤ Z0 by linarith)]
      simpa [sub_zero] using intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (2 - m)) Z0
        (a := 0) (b := H)
    rw [hsub, integral_rpow_hopper hs1 (by linarith)]
    have hRrat : hopperRadius Z0 α H / hopperRadius Z0 α 0 = (Z0 - H) / Z0 := by
      unfold hopperRadius; rw [sub_zero]; field_simp [htan.ne']
    rw [hRrat]
    have hpow3 : (Z0 - H) ^ (3 - m) = (Z0 - H) ^ (-m) * (Z0 - H) ^ 3 := by
      rw [← Real.rpow_natCast (Z0 - H) 3, ← Real.rpow_add hs1]
      congr 1; push_cast; ring
    rw [hpow3]
    unfold hopperRadius
    field_simp [htan.ne']
  · exact (hf_meas.ennreal_ofReal.indicator hS_meas).aemeasurable

end GranularArching
