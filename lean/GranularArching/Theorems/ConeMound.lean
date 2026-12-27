-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.DiskEikonal
public import GranularArching.Theorems.GeometryIntegrals
public import GranularArching.Theorems.Mound
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Circular sandpiles: volume moments, basal pressure and friction -/

@[expose] public section

noncomputable section

open scoped Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Free surface of the circular cone of radius `R` and slope angle `θ` on `disk2 R`. -/
def coneMoundHeight (R θ : ℝ) (p : Vec2) : ℝ :=
  R * Real.tan θ * (1 - vec2Norm p / R)

/-- Open solid above the base, with height measured upwards. -/
def coneMound (R θ : ℝ) : Set Vec3 :=
  moundDomain (disk2 R) (coneMoundHeight R θ)

variable {R θ : ℝ}

private theorem mem_disk_iff_norm_lt (hR : 0 < R) (p : Vec2) :
    p ∈ disk2 R ↔ vec2Norm p < R := by
  exact (Real.sqrt_lt' hR).symm

theorem coneMound_measurableSet (R θ : ℝ) : MeasurableSet (coneMound R θ) := by
  have hp : Continuous horiz := by unfold horiz; fun_prop
  have hh : Continuous (coneMoundHeight R θ) := by
    unfold coneMoundHeight vec2Norm vec2NormSq dotProduct
    fun_prop
  exact ((disk2_measurableSet R).preimage hp.measurable).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
      (measurableSet_lt (measurable_pi_apply 2) (hh.comp hp).measurable))

private theorem coneMound_height_bounds (hR : 0 < R) (ht : 0 < Real.tan θ)
    {p : Vec2} (hp : p ∈ disk2 R) :
    0 ≤ coneMoundHeight R θ p ∧ coneMoundHeight R θ p ≤ R * Real.tan θ := by
  have hu : vec2Norm p / R < 1 := (div_lt_one hR).mpr ((mem_disk_iff_norm_lt hR p).mp hp)
  have hl : 0 ≤ vec2Norm p / R := div_nonneg (Real.sqrt_nonneg _) hR.le
  unfold coneMoundHeight
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu.le),
    mul_le_of_le_one_right (by positivity) (sub_le_self _ hl)⟩

private theorem coneMound_box (hR : 0 < R) (ht : 0 < Real.tan θ) :
    coneMound R θ ⊆ Icc (![-R, -R, 0] : Vec3) ![R, R, R * Real.tan θ] := by
  intro x hx
  have hr : vec2NormSq (horiz x) < R ^ 2 := hx.1
  simp [vec2NormSq, dotProduct, horiz, Fin.sum_univ_two] at hr
  have hz := hx.2.2.le.trans (coneMound_height_bounds hR ht hx.1).2
  constructor
  · intro i
    fin_cases i
    · change -R ≤ x 0
      nlinarith [sq_nonneg (x 1)]
    · change -R ≤ x 1
      nlinarith [sq_nonneg (x 0)]
    · exact hx.2.1.le
  · intro i
    fin_cases i
    · change x 0 ≤ R
      nlinarith [sq_nonneg (x 1)]
    · change x 1 ≤ R
      nlinarith [sq_nonneg (x 0)]
    · exact hz

/-- Polar integration on the Euclidean disk in the coordinate space `Vec2`. -/
theorem integral_disk2_radial (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ p in disk2 R, f (vec2Norm p)) = ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * f r := by
  let g := (Iio R).indicator f
  have hnorm (p : Vec2) : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))‖ = vec2Norm p := by
    unfold vec2Norm
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    simp [vec2NormSq, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq]
  have hind : (disk2 R).indicator (fun p => f (vec2Norm p)) =
      fun p : Vec2 => g ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 2))‖ := by
    funext p
    simp only [g, indicator, hnorm, mem_disk_iff_norm_lt hR, mem_Iio]
  rw [← integral_indicator (disk2_measurableSet R), hind,
    (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin 2) => g ‖x‖),
    integral_fun_norm_addHaar _ g]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have harea : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [Measure.real, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hdim, harea, nsmul_eq_mul, smul_eq_mul]
  have hg : (fun r : ℝ => r ^ (2 - 1 : ℕ) • g r) = (Iio R).indicator (fun r => r * f r) := by
    funext r
    by_cases hr : r ∈ Iio R <;> simp [g, hr]
  rw [hg, setIntegral_indicator measurableSet_Iio,
    show Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R from rfl, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  push_cast
  ring

private theorem cone_horiz_mkVec3 (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

/-- Integrate vertical columns before passing to polar coordinates. -/
private theorem integral_cone_columns (hR : 0 < R) (ht : 0 < Real.tan θ)
    {f : Vec3 → ℝ} (hf : Continuous f) :
    (∫ x in coneMound R θ, f x) =
      ∫ p in disk2 R, ∫ z in (0 : ℝ)..coneMoundHeight R θ p, f (mkVec3 p z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  have hi : IntegrableOn f (coneMound R θ) volume :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (coneMound_box hR ht)
  have hΩ := coneMound_measurableSet R θ
  have hcomp := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hΩ).mpr hi)
  rw [Function.comp_def] at hcomp
  rw [← integral_indicator hΩ, ← hmp.integral_comp', integral_prod_symm _ hcomp,
    ← integral_indicator (disk2_measurableSet R)]
  apply integral_congr_ae
  filter_upwards with p
  have he (z : ℝ) : e.symm (z, p) = mkVec3 p z := by
    ext i
    fin_cases i <;> rfl
  have hm (z : ℝ) : e.symm (z, p) ∈ coneMound R θ ↔
      p ∈ disk2 R ∧ z ∈ Ioo 0 (coneMoundHeight R θ p) := by
    simp only [he, coneMound, moundDomain, mem_ofPred_eq, cone_horiz_mkVec3]
    rfl
  by_cases hp : p ∈ disk2 R
  · rw [indicator_of_mem hp, intervalIntegral.integral_of_le (coneMound_height_bounds hR ht hp).1,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with z
    simp only [indicator, hm, hp, true_and]
    rw [he]
  · rw [indicator_of_notMem hp]
    simp [indicator, hm, hp]

/-- Reduction of a volume integral of a continuous function of squared radius
and height to the corresponding iterated integral with Jacobian `2πr`. -/
theorem integral_coneMound (hR : 0 < R) (ht : 0 < Real.tan θ)
    (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    (∫ x in coneMound R θ, F (vec2NormSq (horiz x)) (x 2)) =
      ∫ r in (0 : ℝ)..R, 2 * Real.pi * r *
        ∫ z in (0 : ℝ)..R * Real.tan θ * (1 - r / R), F (r ^ 2) z := by
  have hf : Continuous (fun x : Vec3 => F (vec2NormSq (horiz x)) (x 2)) :=
    hF.comp (show Continuous (fun x : Vec3 => (vec2NormSq (horiz x), x 2)) by
      unfold vec2NormSq dotProduct horiz
      fun_prop)
  rw [integral_cone_columns hR ht hf, ← integral_disk2_radial hR
    (fun r => ∫ z in (0 : ℝ)..R * Real.tan θ * (1 - r / R), F (r ^ 2) z)]
  apply setIntegral_congr_fun (disk2_measurableSet R)
  intro p _
  have hr : vec2Norm p ^ 2 = vec2NormSq p := Real.sq_sqrt (vec2NormSq_nonneg _)
  simp only [cone_horiz_mkVec3, hr, coneMoundHeight]
  rfl

/-- Actual three-dimensional volume, centroid and second moments.
The radial integrals are evaluated by `cone_geometric_moments`. -/
theorem coneMound_moments (hR : 0 < R) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    let Ω := coneMound R θ
    let V := volume.real Ω
    V = 1 / 3 * Real.pi * R ^ 3 * Real.tan θ ∧
    (∫ x in Ω, x 2) / V = 1 / 4 * R * Real.tan θ ∧
    (∫ x in Ω, vec2NormSq (horiz x)) / V = 3 / 10 * R ^ 2 ∧
    (∫ x in Ω, x 2 ^ 2) / V = 1 / 10 * R ^ 2 * Real.tan θ ^ 2 := by
  intro Ω V
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  let h := fun r => R * Real.tan θ * (1 - r / R)
  have hV : V = ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * h r := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
      sub_zero, h, V, Ω] using
      integral_coneMound hR ht (fun _ _ => 1) continuous_const
  have hZ : (∫ x in Ω, x 2) = ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 / 2 * h r ^ 2) := by
    rw [integral_coneMound hR ht (fun _ z => z) continuous_snd]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [h, integral_id]
    ring
  have hI : (∫ x in Ω, vec2NormSq (horiz x)) = ∫ r in (0 : ℝ)..R, 2 * Real.pi * r ^ 3 * h r := by
    rw [integral_coneMound hR ht (fun s _ => s) continuous_fst]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [h, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hJ : (∫ x in Ω, x 2 ^ 2) = ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 / 3 * h r ^ 3) := by
    rw [integral_coneMound hR ht (fun _ z => z ^ 2) (continuous_snd.pow 2)]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [h, integral_pow]
    push_cast
    ring
  obtain ⟨hvol, hz, hi, hj⟩ := cone_geometric_moments hR (mul_pos hR ht)
  rw [hV, hZ, hI, hJ]
  exact ⟨hvol.trans (by ring), hz.trans (by ring), hi, hj.trans (by ring)⟩

/-! ## Basal pressure and base friction -/

/-- Second moment of the pressure `-t_z`, divided by the weight and by `R²`.
Here `γ` is the constant weight per unit volume. -/
def coneMoundBasalMoment (R θ γ : ℝ) (t : Vec3 → Vec3) : ℝ :=
  (∫ p in disk2 R, vec2NormSq p * -(t (mkVec3 p 0) 2)) /
    (volume.real (coneMound R θ) * γ) / R ^ 2

variable {γ φ : ℝ} {ν : Measure Vec3} {σ : Vec3 → Mat3} {t : Vec3 → Vec3}

/-- A traction-free part of the boundary measure contributes zero to every
weak balance. Its support therefore need not be specified. -/
private theorem omit_free_traction {Ω : Set Vec3} {μ : Measure Vec3} {b : Vec3 → Vec3}
    (h : Body Ω (μ + ν) σ b t) (hfree : ∀ᵐ x ∂ν, t x = 0) :
    Body Ω μ σ b t := by
  let _ := h.finite
  obtain ⟨K, hc, hv, hs⟩ := h.compact
  refine ⟨isFiniteMeasure_of_le (μ + ν) (Measure.le_add_right le_rfl),
    ⟨K, hc, hv, (ae_add_measure_iff.mp hs).1⟩, h.stress, h.force,
    fun i => (h.traction i).left_of_add_measure, ?_⟩
  intro U v hU hΩ hd hi hj hk
  have he : (fun x => dotProduct (v x) (t x)) =ᵐ[ν] fun _ => (0 : ℝ) := by
    filter_upwards [hfree] with x hx
    simp [hx]
  have hk' := (integrable_zero _ _ _).congr he.symm
  rw [h.gg U v hU hΩ hd hi hj (hk.add_measure hk'), integral_add_measure hk hk',
    integral_congr_ae he, integral_zero, add_zero]

/-- Theorem 4(2–3) for a homogeneous circular cone. Equilibrium and the
interior yield condition suffice for the moment bound. A Coulomb condition
is used only for the last implication. -/
theorem coneMound_cohesionless
    (hR : 0 < R) (hθ : 0 < θ ∧ θ < Real.pi / 2)
    (hγ : 0 < γ) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (h : Body (coneMound R θ) (moundBaseMeasure (disk2 R) + ν) σ (fun _ => (-γ) • eZ) t)
    (hMC : ∀ᵐ x ∂volume.restrict (coneMound R θ), InMohrCoulombZero φ (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    let P := coneMoundBasalMoment R θ γ t
    let cap := min 1 (3 / 10 + 1 / 5 * K_p φ * Real.tan θ ^ 2)
    3 / 10 + 1 / 5 * K_a φ * Real.tan θ ^ 2 ≤ P ∧ P ≤ cap ∧ 3 / 10 < P ∧
    ∀ μbase : ℝ, (∀ᵐ p ∂volume.restrict (disk2 R),
      vec2Norm (horiz (t (mkVec3 p 0))) ≤ μbase * -(t (mkVec3 p 0) 2)) →
      0 < (1 / 2 * K_a φ * Real.tan θ) / Real.sqrt cap ∧
      (1 / 2 * K_a φ * Real.tan θ) / Real.sqrt cap ≤ μbase := by
  intro P cap
  obtain ⟨hV, hZ, hI, hJ⟩ := coneMound_moments hR hθ
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hW : 0 < ∫ _ in coneMound R θ, γ := by
    rw [setIntegral_const, smul_eq_mul, hV]
    positivity
  have hz : ∀ᵐ x ∂volume.restrict (coneMound R θ), 0 < x 2 :=
    (ae_restrict_mem (coneMound_measurableSet R θ)).mono fun _ hx => hx.2.1
  have hb := mound_cohesionless (ν := 0) (ρg := fun _ => γ)
    (by simpa only [add_zero] using omit_free_traction h hfree)
    hφ hW (disk2_measurableSet R) hR (fun _ hp => le_of_lt hp) hz
    (by simp) (ae_of_all _ fun _ => hγ.le) hMC (by simp)
  dsimp only at hb
  simp only [integral_mul_const, setIntegral_const, smul_eq_mul,
    mul_div_mul_right _ _ hγ.ne', hI, hJ, hZ] at hb
  have hcap :
      min (R ^ 2) (3 / 10 * R ^ 2 + 2 * K_p φ * (1 / 10 * R ^ 2 * Real.tan θ ^ 2)) =
      R ^ 2 * cap := by
    unfold cap
    rw [mul_min_of_nonneg _ _ (sq_nonneg R), mul_one]
    congr 1
    ring
  rw [hcap] at hb
  obtain ⟨hlo, hhi, hstrict, hf⟩ := hb
  have hr : 0 < R ^ 2 := sq_pos_of_pos hR
  unfold P coneMoundBasalMoment
  refine ⟨(le_div_iff₀ hr).mpr (le_trans (le_of_eq (by ring)) hlo),
    (div_le_iff₀ hr).mpr (hhi.trans_eq (mul_comm _ _)),
    (lt_div_iff₀ hr).mpr hstrict, ?_⟩
  intro μbase hμ
  have he : 2 * K_a φ * (1 / 4 * R * Real.tan θ) / Real.sqrt (R ^ 2 * cap) =
      (1 / 2 * K_a φ * Real.tan θ) / Real.sqrt cap := by
    rw [Real.sqrt_mul hr.le, Real.sqrt_sq hR.le]
    field_simp
    ring
  rw [← he]
  exact hf μbase hμ

/-- A pressure equal to the weight of each vertical column gives the
normalized volume moment, exactly `3/10`. -/
theorem coneMound_hydrostatic_moment (hR : 0 < R) (hθ : 0 < θ ∧ θ < Real.pi / 2)
    (hγ : 0 < γ) (hh : ∀ᵐ p ∂volume.restrict (disk2 R),
      -(t (mkVec3 p 0) 2) = γ * coneMoundHeight R θ p) :
    coneMoundBasalMoment R θ γ t = 3 / 10 := by
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have he : (∫ p in disk2 R, vec2NormSq p * -(t (mkVec3 p 0) 2)) =
      (∫ x in coneMound R θ, vec2NormSq (horiz x)) * γ := by
    have hc : Continuous (fun x => vec2NormSq (horiz x)) := by
      unfold vec2NormSq dotProduct horiz
      fun_prop
    rw [integral_cone_columns hR ht hc, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hh] with p hp
    simp only [cone_horiz_mkVec3, intervalIntegral.integral_const, smul_eq_mul, hp]
    ring
  rw [coneMoundBasalMoment, he, mul_div_mul_right _ _ hγ.ne',
    (coneMound_moments hR hθ).2.2.1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]

/-- Neither a hydrostatic basal pressure nor vanishing basal shear a.e.
is compatible with a static cohesionless circular cone. -/
theorem coneMound_exclusions
    (hR : 0 < R) (hθ : 0 < θ ∧ θ < Real.pi / 2)
    (hγ : 0 < γ) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (h : Body (coneMound R θ) (moundBaseMeasure (disk2 R) + ν) σ (fun _ => (-γ) • eZ) t)
    (hMC : ∀ᵐ x ∂volume.restrict (coneMound R θ), InMohrCoulombZero φ (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    (¬ ∀ᵐ p ∂volume.restrict (disk2 R), -(t (mkVec3 p 0) 2) = γ * coneMoundHeight R θ p) ∧
    (¬ ∀ᵐ p ∂volume.restrict (disk2 R), horiz (t (mkVec3 p 0)) = 0) := by
  obtain ⟨_, _, hstrict, hf⟩ := coneMound_cohesionless hR hθ hγ hφ h hMC hfree
  refine ⟨fun hh => hstrict.ne' (coneMound_hydrostatic_moment hR hθ hγ hh), ?_⟩
  intro hs
  obtain ⟨hpos, hle⟩ := hf 0 (by
    filter_upwards [hs] with p hp
    simp [hp, vec2Norm, vec2NormSq])
  exact hpos.not_ge hle

/-- At `θ = φ = 30°` the normalized basal moment lies in `[29/90, 1/2]`.
The friction floor exceeds the estimate using only `r ≤ R` by over 41%. -/
theorem coneMound_thirty_degrees (hR : 0 < R) (hγ : 0 < γ)
    (h : Body (coneMound R (Real.pi / 6)) (moundBaseMeasure (disk2 R) + ν)
      σ (fun _ => (-γ) • eZ) t)
    (hMC : ∀ᵐ x ∂volume.restrict (coneMound R (Real.pi / 6)),
      InMohrCoulombZero (Real.pi / 6) (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    let P := coneMoundBasalMoment R (Real.pi / 6) γ t
    29 / 90 ≤ P ∧ P ≤ 1 / 2 ∧
    ∀ μbase : ℝ, (∀ᵐ p ∂volume.restrict (disk2 R),
      vec2Norm (horiz (t (mkVec3 p 0))) ≤ μbase * -(t (mkVec3 p 0) 2)) →
      Real.sqrt 6 / 18 ≤ μbase ∧ 0.1360 < Real.sqrt 6 / 18 ∧
      141 / 100 * (Real.sqrt 3 / 18) < Real.sqrt 6 / 18 ∧
      0.0962 < Real.sqrt 3 / 18 := by
  have ha : 0 < Real.pi / 6 ∧ Real.pi / 6 < Real.pi / 2 :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨hlo, hhi, _, hf⟩ := coneMound_cohesionless hR ha hγ ha h hMC hfree
  have htan : Real.tan (Real.pi / 6) ^ 2 = 1 / 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six, div_pow,
      div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  norm_num [K_a, K_p, Real.sin_pi_div_six, htan] at hlo hhi
  refine ⟨hlo, hhi, ?_⟩
  intro μbase hμ
  obtain ⟨he, _, hsharp⟩ := theorem_4_3_thirty_degree_sharpening
  refine ⟨he.symm.trans_le (hf μbase hμ).2, ?_, hsharp, ?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-! ## Shallow cones -/

/-- Both normalized moment bounds coalesce as the slope tends to zero. -/
theorem coneMound_shallow_bounds (φ : ℝ) :
    Tendsto (fun θ => 3 / 10 + 1 / 5 * K_a φ * Real.tan θ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 10)) ∧
    Tendsto (fun θ => min 1 (3 / 10 + 1 / 5 * K_p φ * Real.tan θ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 10)) := by
  have ht : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp)
  have hb (K : ℝ) : Tendsto (fun θ => 3 / 10 + 1 / 5 * K * Real.tan θ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 10)) := by
    have hc : ContinuousAt (fun θ => 3 / 10 + 1 / 5 * K * Real.tan θ ^ 2) 0 :=
      continuousAt_const.add (continuousAt_const.mul (ht.pow 2))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmin : min (1 : ℝ) (3 / 10) = 3 / 10 := by norm_num
  exact ⟨hb (K_a φ), by simpa only [hmin] using
    (tendsto_const_nhds (x := (1 : ℝ))).min (hb (K_p φ))⟩

/-- The normalized basal moment of any family of admissible cones has the
same shallow limit. No continuity in the stress or traction is needed. -/
theorem coneMound_shallow_limit (hR : 0 < R) (hγ : 0 < γ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (T : ℝ → Vec3 → Vec3)
    (hadm : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ (ν : Measure Vec3) (σ : Vec3 → Mat3),
      Body (coneMound R θ) (moundBaseMeasure (disk2 R) + ν) σ (fun _ => (-γ) • eZ) (T θ) ∧
      (∀ᵐ x ∂volume.restrict (coneMound R θ), InMohrCoulombZero φ (σ x)) ∧
      (∀ᵐ x ∂ν, T θ x = 0)) :
    Tendsto (fun θ => coneMoundBasalMoment R θ γ (T θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 10)) := by
  have hb : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      3 / 10 + 1 / 5 * K_a φ * Real.tan θ ^ 2 ≤ coneMoundBasalMoment R θ γ (T θ) ∧
      coneMoundBasalMoment R θ γ (T θ) ≤ min 1 (3 / 10 + 1 / 5 * K_p φ * Real.tan θ ^ 2) := by
    filter_upwards [hadm, Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with θ ha hθ
    obtain ⟨ν, σ, h, hMC, hfree⟩ := ha
    have he := coneMound_cohesionless hR hθ hγ hφ h hMC hfree
    exact ⟨he.1, he.2.1⟩
  obtain ⟨hlo, hhi⟩ := coneMound_shallow_bounds φ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end GranularArching
