-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Body
public import GranularArching.Theorems.Sandpile

/-! # Sandpiles with basal pressure derived from the interior cone -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {Ω : Set Vec3} {B : Set Vec2} {ν : Measure Vec3}
    {ρg : Vec3 → ℝ} {σ : Vec3 → Mat3} {t : Vec3 → Vec3} {φ R c : ℝ}

private theorem mound_vertical
    (h : Body Ω (moundBaseMeasure B + ν) σ (fun x => (-(ρg x)) • eZ) t)
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    (∫ p in B, -(t (mkVec3 p 0) 2)) = ∫ x in Ω, ρg x := by
  obtain ⟨hi,hj,hk⟩ := h.tests (fun _ => eZ) contDiff_const
  have he := h.gg univ _ isOpen_univ (subset_univ _) contDiffOn_const hi hj hk
  have h1 := hk.left_of_add_measure
  have h2 := hk.right_of_add_measure
  have hf : (∫ x, dotProduct eZ (t x) ∂ν) = 0 := by
    rw [← integral_zero Vec3 ℝ (μ := ν)]
    apply integral_congr_ae
    filter_upwards [hfree] with x hx
    simp [hx]
  rw [integral_add_measure h1 h2, hf, add_zero] at he
  unfold moundBaseMeasure at he h1
  rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1.aestronglyMeasurable] at he
  simp [gradVec_const, frobInner_zero_left, eZ, dotProduct, Fin.sum_univ_three] at he
  rw [integral_neg] at he ⊢
  rw [← he, neg_neg]

private theorem mound_xσz
    (h : Body Ω (moundBaseMeasure B + ν) σ (fun x => (-(ρg x)) • eZ) t) :
    IntegrableOn (fun x => dotProduct (horiz x) (horizShear (σ x))) Ω volume := by
  simp [dotProduct, horiz, horizShear, Fin.sum_univ_two]
  exact (h.volume_mul (continuous_apply 0) (h.stress 0 2)).add
    (h.volume_mul (continuous_apply 1) (h.stress 1 2))

theorem mound_pressure
    (h : Body Ω (moundBaseMeasure B + ν) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hz : ∀ᵐ x ∂volume.restrict Ω, 0 < x 2)
    (hsurf : ∀ᵐ x ∂ν, 0 ≤ x 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) :
    ∀ᵐ p ∂volume.restrict B, 0 ≤ -(t (mkVec3 p 0) 2) ∧
      vec2Norm (horiz (t (mkVec3 p 0))) ≤ Real.tan φ * -(t (mkVec3 p 0) 2) := by
  let _ := h.finite
  have hface : siloBotMeasure B 0 ≤ moundBaseMeasure B + ν := Measure.le_add_right le_rfl
  have hs : ∀ᵐ x ∂moundBaseMeasure B + ν, 0 ≤ x 2 := by
    apply ae_add_measure_iff.mpr
    refine ⟨?_, hsurf⟩
    rw [moundBaseMeasure, ae_map_iff (measurable_mkVec3_const 0).aemeasurable
      (isClosed_le continuous_const (continuous_apply 2)).measurableSet]
    exact ae_of_all _ fun p => le_rfl
  have ht := trace_horizontal (a := -1) (by norm_num) hface
    (by simpa using hz) (by simpa using hs) hφ h.gg h.tests hMC
  filter_upwards [ht] with p hp
  simpa [mul_comm] using hp

/-- Theorem 4(2) including the unilateral contact truncation. -/
theorem mound_bracket_contact
    (h : Body Ω (moundBaseMeasure B + ν) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in Ω, ρg x) (hB : MeasurableSet B)
    (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hz : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ x 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0)
    (hn : ∀ᵐ p ∂volume.restrict B, 0 ≤ -(t (mkVec3 p 0) 2)) :
    let W := ∫ x in Ω, ρg x
    let I := (∫ x in Ω, vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in Ω, x 2 ^ 2 * ρg x) / W
    let P := (∫ p in B, vec2NormSq p * (-(t (mkVec3 p 0) 2))) / W
    let Z := (∫ x in Ω, x 2) / W
    max 0 (I + 2 * K_a φ * J - 8 * c * Real.sqrt (K_a φ) * Z) ≤ P ∧
    P ≤ min (R ^ 2) (I + 2 * K_p φ * J + 8 * c * Real.sqrt (K_p φ) * Z) ∧
    (c = 0 → 0 < J → I < P) := by
  intro W I J P Z
  have hface : siloBotMeasure B 0 ≤ moundBaseMeasure B + ν := Measure.le_add_right le_rfl
  have hr : IntegrableOn (fun p => vec2NormSq p * -(t (mkVec3 p 0) 2)) B volume := by
    simp_rw [mul_neg]
    exact (h.flat_integrable hface 2
      (show Continuous vec2NormSq by unfold vec2NormSq dotProduct; fun_prop)).neg
  have cap := theorem_4_2_geom_cap hB hW hR hn (mound_vertical h hfree) (h.flat_vertical hface).neg hr
  have h0 : 0 ≤ P := by
    apply div_nonneg _ hW.le
    apply integral_nonneg_of_ae
    filter_upwards [hn] with p hp using mul_nonneg (vec2NormSq_nonneg _) hp
  have tz := h.tests _ (contDiffOn_univ.mp (contDiffOn_z_eZ univ))
  have tz2 := h.tests _ (contDiffOn_univ.mp (contDiffOn_half_zSq_eZ univ))
  have tr := h.tests _ (contDiffOn_univ.mp (contDiffOn_half_rSq_eZ univ))
  have tzh := h.tests _ (contDiffOn_univ.mp (contDiffOn_z_horiz univ))
  have th := h.tests _ contDiff_horizVec3
  have hσh := (h.stress 0 0).add (h.stress 1 1)
  have hb := theorem_4_2_sandpile_bracket hφ hW hB hz hMC hfree h.gg
    tz.1 tz.2.1 tz.2.2 tz2.1 tz2.2.1 tz2.2.2 tr.1 tr.2.1 tr.2.2
    tzh.1 tzh.2.1 tzh.2.2 th.1 th.2.1 th.2.2 (h.volume_mul (continuous_apply 2) hσh)
    (mound_xσz h) (h.volume_mul (continuous_apply 2) (h.stress 2 2))
    (h.integrable (continuous_apply 2))
  exact ⟨max_le h0 hb.1, le_min cap hb.2.1, hb.2.2⟩


private theorem positive_moment {f : Vec3 → ℝ} (hW : 0 < ∫ x in Ω, ρg x)
    (hρ : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ρg x)
    (hf : ∀ᵐ x ∂volume.restrict Ω, 0 < f x)
    (hi : IntegrableOn (fun x => f x * ρg x) Ω volume) :
    0 < ∫ x in Ω, f x * ρg x := by
  have hiρ := Integrable.of_integral_ne_zero hW.ne'
  have hp := (integral_pos_iff_support_of_nonneg_ae hρ hiρ).mp hW
  have hnn : 0 ≤ᵐ[volume.restrict Ω] (fun x => f x * ρg x) := by
    filter_upwards [hρ,hf] with x h1 h2 using mul_nonneg h2.le h1
  refine (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr (hp.trans_le (measure_mono_ae ?_))
  filter_upwards [hf] with x hx
  exact fun h => mul_ne_zero hx.ne' h

/-- Theorem 4(2–3) with no contact sign hypothesis. The geometric cap and
strict hydrostatic exclusion hold before specifying any base friction.
A Coulomb bound forces a strictly positive friction coefficient. -/
theorem mound_cohesionless
    (h : Body Ω (moundBaseMeasure B + ν) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in Ω, ρg x) (hB : MeasurableSet B)
    (hR0 : 0 < R) (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hz : ∀ᵐ x ∂volume.restrict Ω, 0 < x 2)
    (hsurf : ∀ᵐ x ∂ν, 0 ≤ x 2)
    (hρ : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ρg x)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    let W := ∫ x in Ω, ρg x
    let I := (∫ x in Ω, vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in Ω, x 2 ^ 2 * ρg x) / W
    let P := (∫ p in B, vec2NormSq p * (-(t (mkVec3 p 0) 2))) / W
    let Z := (∫ x in Ω, x 2 * ρg x) / W
    let cap := min (R ^ 2) (I + 2 * K_p φ * J)
    I + 2 * K_a φ * J ≤ P ∧ P ≤ cap ∧ I < P ∧
    ∀ μbase : ℝ, (∀ᵐ p ∂volume.restrict B,
      vec2Norm (horiz (t (mkVec3 p 0))) ≤ μbase * -(t (mkVec3 p 0) 2)) →
      0 < 2 * K_a φ * Z / Real.sqrt cap ∧ 2 * K_a φ * Z / Real.sqrt cap ≤ μbase := by
  intro W I J P Z cap
  have ht := mound_pressure h hφ hz hsurf hMC
  have hn := ht.mono fun _ hp => hp.1
  have hz0 := hz.mono fun _ hx => hx.le
  have hMC0 : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ 0 (σ x) := by
    simpa [InMohrCoulomb] using hMC
  have hb := mound_bracket_contact h hφ hW hB hR hz0 hMC0 hfree hn
  dsimp only at hb
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at hb
  have hρi := Integrable.of_integral_ne_zero hW.ne'
  have hJ := positive_moment hW hρ (f := fun x => x 2 ^ 2)
    (hz.mono fun _ hx => sq_pos_of_pos hx) (h.volume_mul (by fun_prop) hρi)
  have hj : 0 < J := div_pos hJ hW
  have hi : 0 ≤ I := by
    apply div_nonneg _ hW.le
    apply integral_nonneg_of_ae
    filter_upwards [hρ] with x hx using mul_nonneg (vec2NormSq_nonneg _) hx
  have hiP : I < P := hb.2.2 trivial hj
  refine ⟨(le_max_right _ _).trans hb.1, hb.2.1, hiP, ?_⟩
  intro μbase hf
  have hface : siloBotMeasure B 0 ≤ moundBaseMeasure B + ν := Measure.le_add_right le_rfl
  have hzcm : 0 < Z := div_pos
    (positive_moment hW hρ hz (h.volume_mul (continuous_apply 2) hρi)) hW
  have hcap : 0 < cap := (hi.trans_lt hiP).trans_le hb.2.1
  have hKa := K_a_pos hφ
  refine ⟨by positivity, ?_⟩
  have tz := h.tests _ (contDiffOn_univ.mp (contDiffOn_z_eZ univ))
  have tz2 := h.tests _ (contDiffOn_univ.mp (contDiffOn_half_zSq_eZ univ))
  have tr := h.tests _ (contDiffOn_univ.mp (contDiffOn_half_rSq_eZ univ))
  have tzh := h.tests _ (contDiffOn_univ.mp (contDiffOn_z_horiz univ))
  have th := h.tests _ contDiff_horizVec3
  have hσh := (h.stress 0 0).add (h.stress 1 1)
  have tc := h.tests (fun _ => eZ) contDiff_const
  refine theorem_4_3_sandpile_base_friction hφ hW hJ hR0 hB hR hz0 hρ hMC hfree h.gg
    (hn.and hf) tc.1 tc.2.2
    tz.1 tz.2.1 tz.2.2 tz2.1 tz2.2.1 tz2.2.2 tr.1 tr.2.1 tr.2.2
    tzh.1 tzh.2.1 tzh.2.2 th.1 th.2.1 th.2.2 (h.volume_mul (continuous_apply 2) hσh)
    (mound_xσz h) (h.volume_mul (continuous_apply 2) (h.stress 2 2))
    (h.integrable (continuous_apply 2)) hσh (h.stress 2 2) (h.flat_moment hface)
    (h.flat_vertical hface).neg ?_ ?_
  · simp_rw [mul_neg]
    exact (h.flat_integrable hface 2 (show Continuous vec2Norm by
      unfold vec2Norm vec2NormSq dotProduct; fun_prop)).neg
  · simp_rw [mul_neg]
    exact (h.flat_integrable hface 2 (show Continuous vec2NormSq by
      unfold vec2NormSq dotProduct; fun_prop)).neg

end GranularArching
