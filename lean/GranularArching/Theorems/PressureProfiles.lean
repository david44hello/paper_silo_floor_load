-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Mound
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Column weights and hydrostatic exclusion for a mound of arbitrary shape -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter

namespace GranularArching

variable {B : Set Vec2} {h : Vec2 → ℝ} {γ : ℝ}

private lemma horiz_moundPoint (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

lemma moundDomain_nonempty_iff :
    (moundDomain B h).Nonempty ↔ ∃ p ∈ B, 0 < h p := by
  constructor
  · rintro ⟨x, hx, hz, ht⟩
    exact ⟨horiz x, hx, hz.trans ht⟩
  · rintro ⟨p, hp, hpos⟩
    obtain ⟨z, hz, ht⟩ := exists_between hpos
    refine ⟨mkVec3 p z, ?_⟩
    simp only [moundDomain, mem_ofPred_eq, horiz_moundPoint]
    exact ⟨hp, hz, ht⟩

lemma isOpen_moundDomain (hB : IsOpen B) (hh : ContinuousOn h B) :
    IsOpen (moundDomain B h) := by
  have hc : Continuous horiz := by unfold horiz; fun_prop
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ht : ContinuousAt (fun y => h (horiz y)) x :=
    (hh.continuousAt (hB.mem_nhds hx.1)).comp hc.continuousAt
  have hz : ContinuousAt (fun y => y 2) x := (continuous_apply 2).continuousAt
  exact inter_mem ((hB.preimage hc).mem_nhds hx.1)
    (inter_mem (continuousAt_const.eventually_lt hz hx.2.1) (hz.eventually_lt ht hx.2.2))

/-- Integration on the mound by vertical sections, with no regularity required
of the integrand beyond integrability on the mound. -/
theorem moundDomain_fubini (hB : MeasurableSet B) (hm : MeasurableSet (moundDomain B h))
    {f : Vec3 → ℝ} (hi : IntegrableOn f (moundDomain B h) volume) :
    IntegrableOn (fun p => ∫ z in Ioo (0 : ℝ) (h p), f (mkVec3 p z)) B volume ∧
    (∫ x in moundDomain B h, f x) =
      ∫ p in B, ∫ z in Ioo (0 : ℝ) (h p), f (mkVec3 p z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  let S := e.symm ⁻¹' moundDomain B h
  have hs : MeasurableSet S := hm.preimage e.symm.measurable
  have hp : IntegrableOn (fun q => f (e.symm q)) S (volume.prod volume) :=
    (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding
      (f := f) (s := moundDomain B h)).mpr hi
  have hi' := hp.integrable_indicator hs
  have he (z : ℝ) (p : Vec2) : e.symm (z, p) = mkVec3 p z := by
    change Fin.insertNth (2 : Fin 3) z p = mkVec3 p z
    ext i
    fin_cases i <;> rfl
  have hslice : (fun p => ∫ z, S.indicator (fun q => f (e.symm q)) (z, p)) =
      B.indicator (fun p => ∫ z in Ioo (0 : ℝ) (h p), f (mkVec3 p z)) := by
    funext p
    have hz (z : ℝ) : mkVec3 p z 2 = z := rfl
    by_cases hb : p ∈ B
    · rw [indicator_of_mem hb, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with z
      simp [indicator, S, moundDomain, he, horiz_moundPoint, hz, hb]
    · rw [indicator_of_notMem hb]
      simp [indicator, S, moundDomain, he, horiz_moundPoint, hb]
  constructor
  · rw [← integrable_indicator_iff hB, ← hslice]
    exact hi'.integral_prod_right
  · rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f (moundDomain B h),
      ← integral_indicator hs, integral_prod_symm _ hi', hslice, integral_indicator hB]

/-- A horizontal weight integrated against the hydrostatic pressure gives
exactly its integral against the constant weight density in the bulk. -/
theorem mound_hydrostatic_weight (hB : MeasurableSet B) (hm : MeasurableSet (moundDomain B h))
    (hh : ∀ p ∈ B, 0 ≤ h p) {w : Vec2 → ℝ}
    (hi : IntegrableOn (fun x => w (horiz x) * γ) (moundDomain B h) volume) :
    IntegrableOn (fun p => w p * (γ * h p)) B volume ∧
    (∫ p in B, w p * (γ * h p)) = ∫ x in moundDomain B h, w (horiz x) * γ := by
  obtain ⟨hi', he⟩ := moundDomain_fubini hB hm hi
  have hs : (fun p => ∫ z in Ioo (0 : ℝ) (h p), w (horiz (mkVec3 p z)) * γ)
      =ᵐ[volume.restrict B] fun p => w p * (γ * h p) := by
    filter_upwards [ae_restrict_mem hB] with p hp
    simp only [horiz_moundPoint, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (hh p hp), sub_zero]
    ring
  exact ⟨hi'.congr hs, (integral_congr_ae hs).symm.trans he.symm⟩

private lemma constant_weight_mean (Ω : Set Vec3) (f : Vec3 → ℝ) (hγ : 0 < γ) :
    (∫ x in Ω, f x * γ) / (γ * volume.real Ω) = (∫ x in Ω, f x) / volume.real Ω := by
  rw [integral_mul_const, mul_comm γ, mul_div_mul_right _ _ hγ.ne']

/-- Geometric moments of a bounded nonempty mound. The hydrostatic profile
has total load `W` and normalized radial second moment `I`. The vertical
second moment `J` is strictly positive. Here `γ` is the constant weight
per unit volume. -/
theorem mound_hydrostatic_moments (hB : MeasurableSet B)
    (hm : IsOpen (moundDomain B h)) (hb : Bornology.IsBounded (moundDomain B h))
    (hne : (moundDomain B h).Nonempty) (hh : ∀ p ∈ B, 0 ≤ h p) (hγ : 0 < γ) :
    let Ω := moundDomain B h
    let V := volume.real Ω
    let W := γ * V
    let I := (∫ x in Ω, vec2NormSq (horiz x)) / V
    let J := (∫ x in Ω, x 2 ^ 2) / V
    0 < V ∧ 0 < W ∧ 0 < J ∧ (∫ p in B, γ * h p) = W ∧
      (∫ p in B, vec2NormSq p * (γ * h p)) / W = I := by
  intro Ω V W I J
  have hV : 0 < V := ENNReal.toReal_pos (hm.measure_ne_zero volume hne)
    hb.measure_lt_top.ne
  have hi {f : Vec3 → ℝ} (hf : Continuous f) : IntegrableOn f Ω volume :=
    (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hz : 0 < ∫ x in Ω, x 2 ^ 2 := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x => sq_nonneg (x 2)) (hi (by fun_prop))).mpr
    apply (hm.measure_pos volume hne).trans_le
    exact measure_mono fun x hx => ⟨(sq_pos_of_pos hx.2.1).ne', hx⟩
  refine ⟨hV, mul_pos hγ hV, div_pos hz hV, ?_, ?_⟩
  · have hw := (mound_hydrostatic_weight hB hm.measurableSet hh
      (γ := γ) (w := fun _ => 1) (hi (by fun_prop))).2
    simpa only [one_mul, mul_one, setIntegral_const, smul_eq_mul, mul_comm, W, V, Ω] using hw
  · have hr := (mound_hydrostatic_weight hB hm.measurableSet hh
      (γ := γ) (w := vec2NormSq) (hi (by unfold vec2NormSq dotProduct horiz; fun_prop))).2
    rw [hr]
    exact constant_weight_mean Ω (fun x => vec2NormSq (horiz x)) hγ

variable {Ω : Set Vec3} {μ ν : Measure Vec3} {σ : Vec3 → Mat3}
    {b t : Vec3 → Vec3} {φ : ℝ}

private lemma bounded_open_body (body : Body Ω μ σ b t) (hm : IsOpen Ω) :
    Bornology.IsBounded Ω := by
  obtain ⟨K, hc, hs, _⟩ := body.compact
  have hzero : volume (Ω \ K) = 0 := by
    rw [sdiff_eq, inter_comm, ← Measure.restrict_apply hc.isClosed.measurableSet.compl]
    exact hs
  exact hc.isBounded.subset (sdiff_eq_empty.mp
    ((hm.sdiff hc.isClosed).eq_empty_of_measure_zero hzero))

-- A traction-free part contributes zero to every boundary test. Removing it
-- avoids any auxiliary support assumption on the free-surface measure.
private lemma body_of_free_boundary (body : Body Ω (μ + ν) σ b t)
    (hfree : ∀ᵐ x ∂ν, t x = 0) : Body Ω μ σ b t := by
  refine ⟨?_, ?_, body.stress, body.force, fun i => (body.traction i).left_of_add_measure, ?_⟩
  · have hle : μ ≤ μ + ν := Measure.le_add_right le_rfl
    exact ⟨(hle univ).trans_lt body.finite.measure_univ_lt_top⟩
  · obtain ⟨K, hc, hs, ht⟩ := body.compact
    exact ⟨K, hc, hs, (ae_add_measure_iff.mp ht).1⟩
  · intro U v hU hsub hv hi hj hk
    have he : (fun x => dotProduct (v x) (t x)) =ᵐ[ν] fun _ => (0 : ℝ) := by
      filter_upwards [hfree] with x hx
      simp [hx]
    have hzero := (integrable_zero _ _ _).congr he.symm
    have hh := body.gg U v hU hsub hv hi hj (hk.add_measure hzero)
    rwa [integral_add_measure hk hzero, integral_congr_ae he, integral_zero, add_zero] at hh

-- The compact carrier bounds the base up to a null set. This is enough
-- to apply the radius bound without prescribing a radius for the profile.
private lemma bounded_mound_base (hB : MeasurableSet B)
    (body : Body Ω (moundBaseMeasure B) σ b t) :
    ∃ (D : Set Vec2) (R : ℝ), MeasurableSet D ∧ volume.restrict D = volume.restrict B ∧
      0 < R ∧ ∀ p ∈ D, vec2NormSq p ≤ R ^ 2 := by
  obtain ⟨K, hc, _, hs⟩ := body.compact
  have hs' := ae_of_ae_map (measurable_mkVec3_const 0).aemeasurable hs
  let S := (fun p => mkVec3 p 0) ⁻¹' K
  have hS : MeasurableSet S := hc.measurableSet.preimage (measurable_mkVec3_const 0)
  have hf : Continuous (fun x => vec2NormSq (horiz x)) := by
    unfold vec2NormSq dotProduct horiz
    fun_prop
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨S ∩ B, |M| + 1, hS.inter hB, ?_, by positivity, ?_⟩
  · rw [← Measure.restrict_restrict hS]
    exact Measure.restrict_eq_self_of_ae_mem hs'
  · intro p hp
    have hMp := hM (mkVec3 p 0) hp.1
    rw [horiz_moundPoint, Real.norm_eq_abs] at hMp
    exact ((le_abs_self _).trans hMp).trans ((le_abs_self M).trans
      (by nlinarith [abs_nonneg M, sq_nonneg |M|]))

private lemma mound_total_pressure
    (body : Body Ω (moundBaseMeasure B) σ (fun _ => (-γ) • eZ) t) :
    (∫ p in B, -(t (mkVec3 p 0) 2)) = γ * volume.real Ω := by
  obtain ⟨hi, hj, hk⟩ := body.tests (fun _ => eZ) contDiff_const
  have he := body.gg univ _ isOpen_univ (subset_univ _) contDiffOn_const hi hj hk
  unfold moundBaseMeasure at he hk
  rw [integral_map (measurable_mkVec3_const 0).aemeasurable hk.aestronglyMeasurable] at he
  simp only [gradVec_const, frobInner_zero_left, integral_zero, add_zero] at he
  simp [eZ, dotProduct, Fin.sum_univ_three] at he
  rw [integral_neg, ← he]
  simp [mul_comm]

/-- Theorem 4(2) for a constant positive weight density. The actual and
hydrostatic profiles have the same load. The actual second moment strictly
exceeds the hydrostatic one, ruling out equality almost everywhere. -/
theorem mound_hydrostatic_exclusion
    (body : Body (moundDomain B h) (moundBaseMeasure B + ν) σ (fun _ => (-γ) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hγ : 0 < γ)
    (hB : MeasurableSet B) (hm : IsOpen (moundDomain B h))
    (hne : (moundDomain B h).Nonempty) (hh : ∀ p ∈ B, 0 ≤ h p)
    (hMC : ∀ᵐ x ∂volume.restrict (moundDomain B h), InMohrCoulombZero φ (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    let Ω := moundDomain B h
    let V := volume.real Ω
    let W := γ * V
    let I := (∫ x in Ω, vec2NormSq (horiz x)) / V
    let J := (∫ x in Ω, x 2 ^ 2) / V
    let P := (∫ p in B, vec2NormSq p * (-(t (mkVec3 p 0) 2))) / W
    let H := (∫ p in B, vec2NormSq p * (γ * h p)) / W
    0 < W ∧ 0 < J ∧
    (∫ p in B, -(t (mkVec3 p 0) 2)) = W ∧ (∫ p in B, γ * h p) = W ∧
    H = I ∧ I + 2 * K_a φ * J ≤ P ∧ P ≤ I + 2 * K_p φ * J ∧ H < P ∧
    ¬ (∀ᵐ p ∂volume.restrict B, -(t (mkVec3 p 0) 2) = γ * h p) := by
  intro Ω V W I J P H
  obtain ⟨_, hW, hJ, hload, hH⟩ := mound_hydrostatic_moments hB hm
    (bounded_open_body body hm) hne hh hγ
  have hbase := body_of_free_boundary body hfree
  obtain ⟨D, R, hD, hDB, hR, hbound⟩ := bounded_mound_base hB hbase
  have hbody : Body Ω (moundBaseMeasure D + 0) σ (fun _ => (-γ) • eZ) t := by
    rw [add_zero, moundBaseMeasure, hDB]
    exact hbase
  have hw : (∫ _ in Ω, γ) = W := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hz : ∀ᵐ x ∂volume.restrict Ω, 0 < x 2 :=
    (ae_restrict_mem hm.measurableSet).mono fun _ hx => hx.2.1
  have hbr := mound_cohesionless (ρg := fun _ => γ) (ν := 0) hbody hφ
    (hw.symm ▸ hW) hD hR hbound hz (by simp) (ae_of_all _ fun _ => hγ.le) hMC (by simp)
  have hI' : (∫ x in Ω, vec2NormSq (horiz x) * γ) / W = I :=
    constant_weight_mean Ω (fun x => vec2NormSq (horiz x)) hγ
  have hJ' : (∫ x in Ω, x 2 ^ 2 * γ) / W = J :=
    constant_weight_mean Ω (fun x => x 2 ^ 2) hγ
  have hb := And.intro hbr.1 (And.intro (hbr.2.1.trans (min_le_right _ _)) hbr.2.2.1)
  rw [hDB, hw, hI', hJ'] at hb
  have hlt : H < P := hH.trans_lt hb.2.2
  refine ⟨hW, hJ, mound_total_pressure hbase, hload, hH, hb.1, hb.2.1, hlt, ?_⟩
  intro heq
  apply hlt.ne'
  exact congrArg (fun a => a / W) (integral_congr_ae
    (heq.mono fun p hp => congrArg (vec2NormSq p * ·) hp))

/-- Direct profile exclusion for a continuous nonnegative height on an open
base, assuming only that the height is nonzero somewhere on that base. -/
theorem mound_not_hydrostatic_of_continuousOn
    (body : Body (moundDomain B h) (moundBaseMeasure B + ν) σ (fun _ => (-γ) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hγ : 0 < γ)
    (hB : IsOpen B) (hc : ContinuousOn h B)
    (hh : ∀ p ∈ B, 0 ≤ h p) (hne : ∃ p ∈ B, h p ≠ 0)
    (hMC : ∀ᵐ x ∂volume.restrict (moundDomain B h), InMohrCoulombZero φ (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    ¬ (∀ᵐ p ∂volume.restrict B, -(t (mkVec3 p 0) 2) = γ * h p) := by
  obtain ⟨p, hp, hne⟩ := hne
  have hm := moundDomain_nonempty_iff.mpr ⟨p, hp, (hh p hp).lt_of_ne hne.symm⟩
  obtain ⟨_, _, _, _, _, _, _, _, hexcl⟩ := mound_hydrostatic_exclusion body hφ hγ
    hB.measurableSet (isOpen_moundDomain hB hc) hm hh hMC hfree
  exact hexcl

end GranularArching
