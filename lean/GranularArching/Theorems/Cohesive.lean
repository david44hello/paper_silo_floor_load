-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloFloor

/-!
# Corollary 1.2 — Cohesive circular silo

Use the two exponential tests on the original Gauss–Green balance. The isotropic
shift enters only in the pointwise Mohr–Coulomb estimate. This keeps the wall
adhesion term separate from the internal cohesion term.

`corollary_1_2_cohesive_silo` gives the positive-friction formula.
`corollary_1_2_zero_wall_friction` proves the endpoint directly. The two
one-sided limits concern the lower envelope with the other data fixed.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Arclength on the circle of radius `R > 0`, parametrized by distance along the circle. -/
def circlePerimeterMeasure (R : ℝ) : Measure Vec2 :=
  (volume.restrict (Ioo 0 (2 * Real.pi * R))).map
    (fun s => ![R * Real.cos (s / R), R * Real.sin (s / R)])

/-- Three-dimensional Coulomb law on the circular wall, with outward normal
`p / R`, azimuthal tangent and vertical tangent. The traction is unshifted. -/
def CircularWallCoulomb (R H μw cw : ℝ) (t_n : Vec3 → Vec3) : Prop :=
  ∀ᵐ pz ∂((circlePerimeterMeasure R).prod (volume.restrict (Ioo 0 H))),
    let n := R⁻¹ • pz.1
    let tr := t_n (mkVec3 pz.1 pz.2)
    let σnn := dotProduct n (horiz tr)
    let σnt := dotProduct (horizTangent n) (horiz tr)
    0 ≤ σnn ∧ Real.sqrt (tr 2 ^ 2 + σnt ^ 2) ≤ μw * σnn + cw

private lemma measurable_circleParam (R : ℝ) :
    Measurable (fun s : ℝ => (![R * Real.cos (s / R), R * Real.sin (s / R)] : Vec2)) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- Total arclength of the wall cross-section. -/
lemma circlePerimeterMeasure_univ {R : ℝ} (hR : 0 < R) :
    (circlePerimeterMeasure R).real univ = 2 * Real.pi * R := by
  rw [Measure.real, circlePerimeterMeasure, Measure.map_apply (measurable_circleParam R)
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by positivity)]

private lemma circlePerimeterMeasure_ae (R : ℝ) :
    ∀ᵐ p ∂circlePerimeterMeasure R, vec2NormSq p = R ^ 2 := by
  have hm : Continuous (fun p : Vec2 => vec2NormSq p) := by
    simp only [vec2NormSq, dotProduct, Fin.sum_univ_two]
    fun_prop
  rw [circlePerimeterMeasure, ae_map_iff (measurable_circleParam R).aemeasurable
    (measurableSet_eq_fun hm.measurable measurable_const)]
  filter_upwards with s
  simp [vec2NormSq, dotProduct, Fin.sum_univ_two]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (s / R)

private lemma measurable_diskCylinder (R H : ℝ) :
    MeasurableSet (siloDomain (disk2 R) H) := by
  have hm : Measurable (horiz : Vec3 → Vec2) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp [horiz] <;> fun_prop
  exact ((disk2_measurableSet R).preimage hm).inter
    (measurableSet_Ioo.preimage (measurable_pi_apply (2 : Fin 3)))

/-! ## Integrability of the tests from componentwise L¹ data -/

private def cylinderBox (R H : ℝ) : Set Vec3 := Icc ![-R, -R, 0] ![R, R, H]

private lemma mem_cylinderBox {R H : ℝ} (hR : 0 < R) {x : Vec3}
    (hp : vec2NormSq (horiz x) ≤ R ^ 2) (hz : x 2 ∈ Icc 0 H) :
    x ∈ cylinderBox R H := by
  simp [vec2NormSq, horiz, dotProduct, Fin.sum_univ_two] at hp
  have hx : |x 0| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨hR.le, by nlinarith [sq_nonneg (x 1)]⟩
  have hy : |x 1| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨hR.le, by nlinarith [sq_nonneg (x 0)]⟩
  constructor
  · intro i
    fin_cases i
    · exact (abs_le.mp hx).1
    · exact (abs_le.mp hy).1
    · exact hz.1
  · intro i
    fin_cases i
    · exact (abs_le.mp hx).2
    · exact (abs_le.mp hy).2
    · exact hz.2

private lemma diskCylinder_subset_box {R H : ℝ} (hR : 0 < R) :
    siloDomain (disk2 R) H ⊆ cylinderBox R H := by
  intro x hx
  exact mem_cylinderBox hR (le_of_lt hx.1) ⟨hx.2.1.le, hx.2.2.le⟩

private lemma horiz_mkVec3_eq (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

private lemma boundary_ae_box {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    ∀ᵐ x ∂siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H, x ∈ cylinderBox R H := by
  have hm : MeasurableSet (cylinderBox R H) := measurableSet_Icc
  have hface : ∀ z ∈ Icc 0 H, ∀ᵐ p ∂volume.restrict (disk2 R), mkVec3 p z ∈ cylinderBox R H := by
    intro z hz
    filter_upwards [ae_restrict_mem (disk2_measurableSet R)] with p hp
    apply mem_cylinderBox hR _ hz
    rw [horiz_mkVec3_eq]
    exact le_of_lt hp
  rw [siloBoundaryMeasure, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (ae_map_iff (p := fun x => x ∈ cylinderBox R H)
      (measurable_mkVec3_const 0).aemeasurable hm).mpr
    exact hface 0 ⟨le_rfl, hH.le⟩
  · apply (ae_map_iff (p := fun x => x ∈ cylinderBox R H)
      (measurable_mkVec3_const H).aemeasurable hm).mpr
    exact hface H ⟨hH.le, le_rfl⟩
  · apply (ae_map_iff (p := fun x => x ∈ cylinderBox R H)
      measurable_mkVec3_prod.aemeasurable hm).mpr
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun pz : Vec2 × ℝ => mkVec3 pz.1 pz.2 ∈ cylinderBox R H)
      (hm.preimage measurable_mkVec3_prod)).mpr
    filter_upwards [circlePerimeterMeasure_ae R] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    apply mem_cylinderBox hR _ ⟨hz.1.le, hz.2.le⟩
    rw [horiz_mkVec3_eq]
    exact hp.le

private lemma integrable_weighted {R H : ℝ} {μ : Measure Vec3}
    (hbox : ∀ᵐ x ∂μ, x ∈ cylinderBox R H) {w f : Vec3 → ℝ}
    (hw : Continuous w) (hf : Integrable f μ) :
    Integrable (fun x => w x * f x) μ := by
  have hcompact : IsCompact (cylinderBox R H) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hw.continuousOn
  exact hf.bdd_mul hw.aestronglyMeasurable (hbox.mono fun x hx => hC x hx)

private lemma integrable_horizontal_moment {R H : ℝ} {μ : Measure Vec3}
    (hbox : ∀ᵐ x ∂μ, x ∈ cylinderBox R H) {f : Vec3 → Vec2}
    (hf : ∀ i, Integrable (fun x => f x i) μ) :
    Integrable (fun x => dotProduct (horiz x) (f x)) μ := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact (integrable_weighted hbox (continuous_apply (0 : Fin 3)) (hf 0)).add
    (integrable_weighted hbox (continuous_apply (1 : Fin 3)) (hf 1))

private lemma integrable_disk_exp {R : ℝ} (hR : 0 < R) (H α : ℝ) :
    IntegrableOn (fun x => Real.exp (α * x 2)) (siloDomain (disk2 R) H) volume := by
  have hc : Continuous (fun x : Vec3 => Real.exp (α * x 2)) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact (show IsCompact (cylinderBox R H)
    from isCompact_Icc)).mono_set (diskCylinder_subset_box hR)

private lemma integral_disk_exp {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (α : ℝ) :
    (∫ x in siloDomain (disk2 R) H, Real.exp (α * x 2)) =
      Real.pi * R ^ 2 * expQuotPos α H := by
  rw [integral_siloDomain_exp hH.le (disk2_measurableSet R)
    (by rw [volume_disk2 hR.le]; exact ENNReal.ofReal_ne_top) α,
    Measure.real, volume_disk2 hR.le, ENNReal.toReal_ofReal (by positivity)]

/-! ## The wall and volume estimates -/

private lemma wall_exp_bound {R H μw cw : ℝ} (hR : 0 < R) (hH : 0 < H)
    {t_n : Vec3 → Vec3} (hWall : CircularWallCoulomb R H μw cw t_n) (α : ℝ)
    (hv : Integrable (fun x => Real.exp (α * x 2) * t_n x 2)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H))
    (hh : Integrable (fun x => μw / R * Real.exp (α * x 2) *
      dotProduct (horiz x) (horiz (t_n x)))
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)) :
    let ν := (circlePerimeterMeasure R).prod (volume.restrict (Ioo 0 H))
    (∫ pz, Real.exp (α * pz.2) * t_n (mkVec3 pz.1 pz.2) 2 ∂ν) ≤
      (∫ pz, μw / R * Real.exp (α * pz.2) *
        dotProduct pz.1 (horiz (t_n (mkVec3 pz.1 pz.2))) ∂ν) +
      cw * (2 * Real.pi * R * expQuotPos α H) := by
  intro ν
  have hwv := hv.right_of_add_measure
  have hwh := hh.right_of_add_measure
  have hv' : Integrable (fun pz => Real.exp (α * pz.2) * t_n (mkVec3 pz.1 pz.2) 2) ν :=
    (integrable_map_measure hwv.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hwv
  have hh' : Integrable (fun pz => μw / R * Real.exp (α * pz.2) *
      dotProduct pz.1 (horiz (t_n (mkVec3 pz.1 pz.2)))) ν := by
    have hw := (integrable_map_measure hwh.aestronglyMeasurable
      measurable_mkVec3_prod.aemeasurable).mp hwh
    simp only [Function.comp_def, horiz_mkVec3_eq] at hw
    exact hw
  have : IsFiniteMeasure (circlePerimeterMeasure R) := by
    unfold circlePerimeterMeasure
    exact Measure.isFiniteMeasure_map _ _
  have hc : Continuous (fun z : ℝ => Real.exp (α * z)) := by fun_prop
  have hz : Integrable (fun z => Real.exp (α * z)) (volume.restrict (Ioo 0 H)) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he : Integrable (fun pz => cw * Real.exp (α * pz.2)) ν :=
    (hz.comp_snd (circlePerimeterMeasure R)).const_mul cw
  have heq : (∫ pz, cw * Real.exp (α * pz.2) ∂ν) =
      cw * (2 * Real.pi * R * expQuotPos α H) := by
    unfold ν
    rw [integral_const_mul, integral_fun_snd (fun z => Real.exp (α * z)),
      circlePerimeterMeasure_univ hR, smul_eq_mul, integral_exp_Ioo α H hH.le]
  rw [← heq, ← integral_add hh' he]
  refine integral_mono_ae hv' (hh'.add he) ?_
  filter_upwards [hWall] with pz hw
  let tr := t_n (mkVec3 pz.1 pz.2)
  let n := R⁻¹ • pz.1
  have hle : tr 2 ≤ μw * dotProduct n (horiz tr) + cw := by
    refine (le_abs_self _).trans (le_trans ?_ hw.2)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hnormal : dotProduct n (horiz tr) = R⁻¹ * dotProduct pz.1 (horiz tr) := by
    simp [n, dotProduct, Fin.sum_univ_two, mul_add, mul_assoc]
  rw [hnormal] at hle
  calc
    Real.exp (α * pz.2) * tr 2 ≤ Real.exp (α * pz.2) *
        (μw * (R⁻¹ * dotProduct pz.1 (horiz tr)) + cw) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = μw / R * Real.exp (α * pz.2) * dotProduct pz.1 (horiz tr) +
        cw * Real.exp (α * pz.2) := by ring

/-- The shifted cone controls the unshifted gradient difference. Only the
diagonal entries change, giving the defect `(α - 2 μw/R) c cot φ`. -/
private lemma cohesive_virial_pointwise {R μw φ c : ℝ} (hR : 0 < R)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 ≤ μw) (hsub : μw < 1 / Real.tan φ)
    {σ : Mat3} (hMC : InMohrCoulomb φ c σ) {p : Vec2} (hp : p ∈ disk2 R) :
    let α := 2 * (μw / R) * K_plus φ μw
    μw / R * (σ 0 0 + σ 1 1 + α * dotProduct p (horizShear σ)) ≤
      α * σ 2 2 + (α - 2 * (μw / R)) * (c / Real.tan φ) := by
  intro α
  let K := K_plus φ μw
  have hK : 0 < K := K_plus_pos hφ hμ hsub
  have hlam := div_nonneg hμ hR.le
  have hA := (lemma_3_upper hφ hμ hK).mpr ⟨hsub, le_rfl⟩
  have hrad : vec2Norm p ≤ R :=
    Real.sqrt_le_iff.mpr ⟨hR.le, le_of_lt hp⟩
  have hbd : |(μw / R) * K| * vec2Norm p ≤ μw * K := by
    rw [abs_of_nonneg (mul_nonneg hlam hK.le)]
    calc
      _ ≤ μw / R * K * R := mul_le_mul_of_nonneg_left hrad (mul_nonneg hlam hK.le)
      _ = μw * K := by rw [mul_right_comm, div_mul_cancel₀ _ hR.ne']
  have hcone := horiz_virial_le_zero hφ hA
    (show InMohrCoulombZero φ (σ + (c / Real.tan φ) • (1 : Mat3)) from hMC) hbd
  have hshear : horizShear (σ + (c / Real.tan φ) • (1 : Mat3)) = horizShear σ := by
    simp [horizShear]
  rw [hshear] at hcone
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hcone
  change μw / R * (σ 0 0 + σ 1 1 + 2 * (μw / R) * K * dotProduct p (horizShear σ)) ≤
    2 * (μw / R) * K * σ 2 2 + (2 * (μw / R) * K - 2 * (μw / R)) * (c / Real.tan φ)
  linear_combination (μw / R) * hcone

private lemma volume_exp_bound {R H μw φ c : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 ≤ μw) (hsub : μw < 1 / Real.tan φ)
    {σ : Vec3 → Mat3}
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain (disk2 R) H), InMohrCoulomb φ c (σ x))
    {α : ℝ} (hα : α = 2 * (μw / R) * K_plus φ μw)
    (hv : IntegrableOn (fun x => α * Real.exp (α * x 2) * σ x 2 2)
      (siloDomain (disk2 R) H) volume)
    (hh : IntegrableOn (fun x => μw / R * Real.exp (α * x 2) *
      (σ x 0 0 + σ x 1 1 + α * dotProduct (horiz x) (horizShear (σ x))))
      (siloDomain (disk2 R) H) volume) :
    (∫ x in siloDomain (disk2 R) H, μw / R * Real.exp (α * x 2) *
      (σ x 0 0 + σ x 1 1 + α * dotProduct (horiz x) (horizShear (σ x)))) ≤
      (∫ x in siloDomain (disk2 R) H, α * Real.exp (α * x 2) * σ x 2 2) +
      (α - 2 * (μw / R)) * (c / Real.tan φ) * (Real.pi * R ^ 2 * expQuotPos α H) := by
  let d := (α - 2 * (μw / R)) * (c / Real.tan φ)
  have hd := (integrable_disk_exp hR H α).const_mul d
  rw [← integral_disk_exp hR hH α, ← integral_const_mul, ← integral_add hv hd]
  refine integral_mono_ae hh (hv.add hd) ?_
  filter_upwards [hMC, ae_restrict_mem (measurable_diskCylinder R H)] with x hx hxD
  have hp := cohesive_virial_pointwise hR hφ hμ hsub hx (p := horiz x) hxD.1
  dsimp only at hp
  rw [← hα] at hp
  dsimp only [d]
  linear_combination Real.exp (α * x 2) * hp

/-! ## Testing the original weak equilibrium -/

private lemma z_mkVec3_eq (p : Vec2) (z : ℝ) : mkVec3 p z 2 = z := rfl

private lemma dot_vertical (w : ℝ) (t : Vec3) :
    dotProduct (w • eZ) t = w * t 2 := by
  simp [eZ, dotProduct, Fin.sum_univ_three]

private lemma dot_horizontal (w : ℝ) (x t : Vec3) :
    dotProduct (w • horizVec3 (horiz x)) t = w * dotProduct (horiz x) (horiz t) := by
  simp [horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, mul_add, mul_assoc]

private lemma vertical_balance {R H ρ g α : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hH : 0 < H)
    (hGG : SatisfiesGaussGreen (siloDomain (disk2 R) H)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hg : IntegrableOn (fun x => α * Real.exp (α * x 2) * σ x 2 2)
      (siloDomain (disk2 R) H) volume)
    (hb : Integrable (fun x => Real.exp (α * x 2) * t_n x 2)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)) :
    ρ * g * (Real.pi * R ^ 2 * expQuotPos α H) +
      (∫ x in siloDomain (disk2 R) H, α * Real.exp (α * x 2) * σ x 2 2) =
    -topSurcharge (disk2 R) t_n + Real.exp (α * H) * bottomForce (disk2 R) H t_n +
      ∫ pz, Real.exp (α * pz.2) * t_n (mkVec3 pz.1 pz.2) 2
        ∂((circlePerimeterMeasure R).prod (volume.restrict (Ioo 0 H))) := by
  have heq := hGG univ (fun x => Real.exp (α * x 2) • eZ) isOpen_univ (subset_univ _)
    (contDiffOn_exp_eZ α univ)
  have hf (w : ℝ) : w * ((ρ * g) • eZ) 2 = ρ * g * w := by simp [eZ, mul_comm]
  simp only [dot_vertical, hf, frobInner_gradVec_exp_eZ] at heq
  specialize heq ((integrable_disk_exp hR H α).const_mul (ρ * g)) hg hb
  rw [integral_const_mul, integral_disk_exp hR hH,
    integral_siloBoundaryMeasure hb.aestronglyMeasurable hb] at heq
  simp only [z_mkVec3_eq, mul_zero, Real.exp_zero, one_mul, integral_const_mul] at heq
  rw [topSurcharge, integral_neg, neg_neg]
  exact heq

private lemma horizontal_balance {R H ρ g α lam : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hGG : SatisfiesGaussGreen (siloDomain (disk2 R) H)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hM0 : topMoment (disk2 R) t_n = 0)
    (hg : IntegrableOn (fun x => lam * Real.exp (α * x 2) *
      (σ x 0 0 + σ x 1 1 + α * dotProduct (horiz x) (horizShear (σ x))))
      (siloDomain (disk2 R) H) volume)
    (hb : Integrable (fun x => lam * Real.exp (α * x 2) * dotProduct (horiz x) (horiz (t_n x)))
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)) :
    (∫ x in siloDomain (disk2 R) H, lam * Real.exp (α * x 2) *
      (σ x 0 0 + σ x 1 1 + α * dotProduct (horiz x) (horizShear (σ x)))) =
    lam * Real.exp (α * H) * bottomMoment (disk2 R) H t_n +
      ∫ pz, lam * Real.exp (α * pz.2) * dotProduct pz.1 (horiz (t_n (mkVec3 pz.1 pz.2)))
        ∂((circlePerimeterMeasure R).prod (volume.restrict (Ioo 0 H))) := by
  have heq := hGG univ (fun x => (lam * Real.exp (α * x 2)) • horizVec3 (horiz x))
    isOpen_univ (subset_univ _) (contDiffOn_exp_horiz lam α univ)
  have hf (x : Vec3) : dotProduct (horiz x) (horiz ((ρ * g) • eZ)) = 0 := by
    simp [horiz, eZ, dotProduct, Fin.sum_univ_two]
  simp only [dot_horizontal, hf, mul_zero, frobInner_gradVec_exp_horiz] at heq
  specialize heq (integrable_zero _ _ _) hg hb
  rw [integral_zero, zero_add, integral_siloBoundaryMeasure hb.aestronglyMeasurable hb] at heq
  rw [topMoment, integral_neg, neg_eq_zero] at hM0
  simp only [z_mkVec3_eq, horiz_mkVec3_eq, mul_zero, Real.exp_zero, mul_one,
    integral_const_mul, hM0, zero_add] at heq
  exact heq

private lemma normalize_exp_balance {α H Q B L : ℝ}
    (h : Q + B * expQuotPos α H ≤ Real.exp (α * H) * L) :
    Q * Real.exp (-α * H) + B * expQuot α H ≤ L := by
  have hcancel : Real.exp (α * H) * Real.exp (-α * H) = 1 := by
    rw [← Real.exp_add, show α * H + -α * H = 0 by ring, Real.exp_zero]
  have hquot : expQuotPos α H * Real.exp (-α * H) = expQuot α H := by
    by_cases ha : α = 0
    · simp [expQuotPos, expQuot, ha]
    · rw [expQuotPos, expQuot, ite_eq_right ha, ite_eq_right ha, div_mul_eq_mul_div, sub_mul,
        hcancel, one_mul]
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-α * H)).le
  rw [add_mul, mul_assoc B, hquot, mul_right_comm _ L, hcancel, one_mul] at hmul
  exact hmul

/-- Lower envelope before dividing by wall friction. This form includes `μw = 0`. -/
def cohesiveSiloBound (R H ρ g φ μw c cw Q : ℝ) : ℝ :=
  let α := 2 * (μw / R) * K_plus φ μw
  Q * Real.exp (-α * H) +
    (ρ * g * (Real.pi * R ^ 2) - cw * (2 * Real.pi * R) -
      (α - 2 * (μw / R)) * (c / Real.tan φ) * (Real.pi * R ^ 2)) * expQuot α H

/-- Virial floor for the original stress and traction, including the case of purely
adhesive wall support. No sign condition on the surcharge or floor traction is needed. -/
theorem cohesive_silo_virial_floor
    {R H ρ g φ μw c cw : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμ : 0 ≤ μw) (hsub : μw < 1 / Real.tan φ)
    (hGG : SatisfiesGaussGreen (siloDomain (disk2 R) H)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain (disk2 R) H), InMohrCoulomb φ c (σ x))
    (hWall : CircularWallCoulomb R H μw cw t_n)
    (hM0 : topMoment (disk2 R) t_n = 0)
    (hσ : ∀ i j, IntegrableOn (fun x => σ x i j) (siloDomain (disk2 R) H) volume)
    (ht : ∀ i, Integrable (fun x => t_n x i)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)) :
    bottomForce (disk2 R) H t_n - (μw / R) * bottomMoment (disk2 R) H t_n ≥
      cohesiveSiloBound R H ρ g φ μw c cw (topSurcharge (disk2 R) t_n) := by
  let α := 2 * (μw / R) * K_plus φ μw
  have hd : ∀ᵐ x ∂volume.restrict (siloDomain (disk2 R) H), x ∈ cylinderBox R H :=
    (ae_restrict_mem (measurable_diskCylinder R H)).mono fun _ hx => diskCylinder_subset_box hR hx
  have hb := boundary_ae_box hR hH
  have he : Continuous (fun x : Vec3 => Real.exp (α * x 2)) := by fun_prop
  have hl := (continuous_const (y := μw / R)).mul he
  have hs := integrable_horizontal_moment (f := fun x => horizShear (σ x)) hd (by
    intro i
    fin_cases i
    · exact hσ 0 2
    · exact hσ 1 2)
  have hm := integrable_horizontal_moment (f := fun x => horiz (t_n x)) hb (by
    intro i
    fin_cases i
    · exact ht 0
    · exact ht 1)
  have hgv := integrable_weighted hd ((continuous_const (y := α)).mul he) (hσ 2 2)
  have hgh := integrable_weighted hd hl (((hσ 0 0).add (hσ 1 1)).add (hs.const_mul α))
  have hbv := integrable_weighted hb he (ht 2)
  have hbh := integrable_weighted hb hl hm
  have h1 := vertical_balance hR hH hGG hgv hbv
  have h2 := horizontal_balance hGG hM0 hgh hbh
  have hw := wall_exp_bound hR hH hWall α hbv hbh
  have hv := volume_exp_bound hR hH hφ hμ hsub hMC (α := α) rfl hgv hgh
  apply normalize_exp_balance (α := α) (H := H)
  dsimp only at hw
  linear_combination h1 - h2 + hw + hv

/-- Convert the volume and perimeter corrections to the common area factor in
the positive-friction formula. -/
lemma cohesiveSiloBound_eq {R H ρ g φ μw c cw Q : ℝ}
    (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμ : 0 < μw) (hsub : μw < 1 / Real.tan φ) :
    let K := K_plus φ μw
    let α := 2 * (μw / R) * K
    cohesiveSiloBound R H ρ g φ μw c cw Q =
      Q * Real.exp (-α * H) + ρ * g * (Real.pi * R ^ 2) * expQuot α H -
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) := by
  intro K α
  have hK : 0 < K := K_plus_pos hφ hμ.le hsub
  have ha : 0 < α := by dsimp [α]; positivity
  have hcorr : (cw * (2 * Real.pi * R) +
      (α - 2 * (μw / R)) * (c / Real.tan φ) * (Real.pi * R ^ 2)) * expQuot α H =
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) := by
    rw [expQuot, ite_eq_right ha.ne']
    dsimp only [α]
    field_simp
    ring
  rw [← hcorr]
  unfold cohesiveSiloBound
  dsimp only
  ring

/-- **Corollary 1.2 (cohesive circular silo).** The centered floor load minus
the scaled shear moment obeys the exponential bound with internal cohesion
`c ≥ 0` and wall adhesion `cw ≥ 0`. Gauss–Green is imposed on the original
field. Componentwise integrability suffices for both tests. -/
theorem corollary_1_2_cohesive_silo
    {R H ρ g φ μw c cw : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (_hc : 0 ≤ c) (_hcw : 0 ≤ cw) (hμ : 0 < μw) (hsub : μw < 1 / Real.tan φ)
    (hGG : SatisfiesGaussGreen (siloDomain (disk2 R) H)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain (disk2 R) H), InMohrCoulomb φ c (σ x))
    (hWall : CircularWallCoulomb R H μw cw t_n)
    (hM0 : topMoment (disk2 R) t_n = 0)
    (hσ : ∀ i j, IntegrableOn (fun x => σ x i j) (siloDomain (disk2 R) H) volume)
    (ht : ∀ i, Integrable (fun x => t_n x i)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)) :
    let K := K_plus φ μw
    let α := 2 * (μw / R) * K
    bottomForce (disk2 R) H t_n - (μw / R) * bottomMoment (disk2 R) H t_n ≥
      topSurcharge (disk2 R) t_n * Real.exp (-α * H) +
      ρ * g * (Real.pi * R ^ 2) * expQuot α H -
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) := by
  dsimp only
  rw [← cohesiveSiloBound_eq hR hφ hμ hsub]
  exact cohesive_silo_virial_floor hR hH hφ hμ.le hsub hGG hMC hWall hM0 hσ ht

/-! ## Vanishing wall friction -/

/-- Direct endpoint at zero wall friction. Vertical balance alone suffices,
even without a cone condition or vanishing top shear moment. -/
theorem corollary_1_2_zero_wall_friction
    {R H ρ g cw : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hH : 0 < H)
    (hGG : SatisfiesGaussGreen (siloDomain (disk2 R) H)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hWall : CircularWallCoulomb R H 0 cw t_n)
    (ht : Integrable (fun x => t_n x 2)
      (siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)) :
    bottomForce (disk2 R) H t_n ≥ topSurcharge (disk2 R) t_n +
      ρ * g * (Real.pi * R ^ 2) * H - 2 * Real.pi * R * H * cw := by
  have h1 := vertical_balance (α := 0) hR hH hGG (by simp) (by simpa using ht)
  have hw := wall_exp_bound hR hH hWall 0 (by simpa using ht) (by simp)
  simp [expQuotPos] at h1 hw
  linear_combination h1 + hw

/-- Continuity of the exponential quotient in its rate, including the removable
singularity at zero. -/
lemma continuous_expQuot_rate (H : ℝ) : Continuous (fun α => expQuot α H) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a = 0
  · subst a
    have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x * H)) H 0 := by
      simpa using ((((hasDerivAt_id' (0 : ℝ)).neg.mul_const H).exp).const_sub 1)
    rw [continuousAt_iff_punctured_nhds]
    have hq : expQuot 0 H = H := by simp [expQuot]
    rw [hq]
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    simp [expQuot, hx0, div_eq_inv_mul]
  · have hc : ContinuousAt (fun x : ℝ => (1 - Real.exp (-x * H)) / x) a := by
      fun_prop (disch := exact ha)
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds ha] with x hx
    simp [expQuot, hx]

/-- Smooth-wall limit of the printed positive-friction lower bound for `F(H)`
with the surcharge and bottom moment held fixed. The perimeter term survives. -/
theorem corollary_1_2_wall_limit {R H ρ g φ c cw Q M : ℝ}
    (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    Tendsto (fun μw =>
      let K := K_plus φ μw
      let α := 2 * (μw / R) * K
      Q * Real.exp (-α * H) + ρ * g * (Real.pi * R ^ 2) * expQuot α H -
        (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
          ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) + (μw / R) * M)
      (𝓝[>] (0 : ℝ)) (𝓝 (Q + ρ * g * (Real.pi * R ^ 2) * H - 2 * Real.pi * R * H * cw)) := by
  have hcos := (cos_pos_of_mem_Ioo hφ).ne'
  have hk : ContinuousAt (fun μw => K_plus φ μw) 0 := by
    unfold K_plus
    fun_prop (disch := simp [hcos])
  have ha : ContinuousAt (fun μw => 2 * (μw / R) * K_plus φ μw) 0 :=
    (continuousAt_const.mul (continuousAt_id.div_const R)).mul hk
  have hq : ContinuousAt (fun μw => expQuot (2 * (μw / R) * K_plus φ μw) H) 0 :=
    (continuous_expQuot_rate H).continuousAt.comp ha
  have hb : ContinuousAt (fun μw => cohesiveSiloBound R H ρ g φ μw c cw Q + (μw / R) * M) 0 := by
    unfold cohesiveSiloBound
    dsimp only
    fun_prop
  have hz : cohesiveSiloBound R H ρ g φ 0 c cw Q + (0 / R) * M =
      Q + ρ * g * (Real.pi * R ^ 2) * H - 2 * Real.pi * R * H * cw := by
    simp [cohesiveSiloBound, expQuot]
    ring
  rw [← hz]
  refine (hb.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (tan_pos_of_mem_Ioo hφ))] with μw hμ
  dsimp only
  rw [cohesiveSiloBound_eq hR hφ hμ.1 hμ.2]

/-! ## Tresca limit -/

private def trescaRadical (φ μw : ℝ) : ℝ :=
  Real.sqrt ((3 + Real.sin φ) ^ 2 + 4 * μw ^ 2 * (1 + Real.sin φ))

/-- Remove the zero of `1 - 1 / K₊` against the pole of `cot φ` before taking
the limit. -/
private lemma cohesive_correction_eq {φ μw c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (c / Real.tan φ) * (1 - 1 / K_plus φ μw) =
      c * Real.cos φ * (1 + (3 + 2 * μw ^ 2) * Real.sin φ + trescaRadical φ μw) /
        (2 + Real.sin φ + Real.sin φ ^ 2 + Real.sin φ * trescaRadical φ μw) := by
  let N := 2 + Real.sin φ + Real.sin φ ^ 2 + Real.sin φ * trescaRadical φ μw
  let D := 2 * (Real.cos φ ^ 2 - μw ^ 2 * Real.sin φ ^ 2)
  have hs := sin_pos_of_mem_Ioo hφ
  have hN : 0 < N := by
    unfold N trescaRadical
    positivity
  have hdiff : N - D = Real.sin φ *
      (1 + (3 + 2 * μw ^ 2) * Real.sin φ + trescaRadical φ μw) := by
    dsimp only [N, D]
    linear_combination -2 * Real.sin_sq_add_cos_sq φ
  have hid : 1 - 1 / K_plus φ μw = (N - D) / N := by
    change 1 - 1 / (N / D) = _
    rw [one_div_div, sub_div, div_self hN.ne']
  rw [hid, hdiff, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
  change c * Real.cos φ / Real.sin φ * (_ / N) = _ / N
  field_simp

/-- The internal cohesion correction has a finite right limit at `φ = 0`. -/
theorem corollary_1_2_tresca_correction (μw c : ℝ) :
    Tendsto (fun φ => (c / Real.tan φ) * (1 - 1 / K_plus φ μw))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + Real.sqrt (9 + 4 * μw ^ 2)) / 2 * c)) := by
  let f := fun φ => c * Real.cos φ *
      (1 + (3 + 2 * μw ^ 2) * Real.sin φ + trescaRadical φ μw) /
        (2 + Real.sin φ + Real.sin φ ^ 2 + Real.sin φ * trescaRadical φ μw)
  have hf : ContinuousAt f 0 := by
    unfold f trescaRadical
    fun_prop (disch := norm_num)
  have hz : f 0 = (1 + Real.sqrt (9 + 4 * μw ^ 2)) / 2 * c := by
    norm_num [f, trescaRadical]
    ring
  rw [← hz]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with φ hφ
  exact (cohesive_correction_eq hφ).symm

/-- Full right limit of the right-hand side of Corollary 1.2 at fixed
positive wall friction. The limiting exponential rate is `2 μw / R`. -/
theorem corollary_1_2_tresca_limit {R H ρ g μw c cw Q : ℝ} (hμ : 0 < μw) :
    let β := 2 * (μw / R)
    Tendsto (fun φ =>
      let K := K_plus φ μw
      let α := 2 * (μw / R) * K
      Q * Real.exp (-α * H) + ρ * g * (Real.pi * R ^ 2) * expQuot α H -
        (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
          ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Q * Real.exp (-β * H) + ρ * g * (Real.pi * R ^ 2) * expQuot β H -
        (Real.pi * R ^ 2) * (1 - Real.exp (-β * H)) *
          ((1 + Real.sqrt (9 + 4 * μw ^ 2)) / 2 * c + cw / μw))) := by
  intro β
  have hk : Tendsto (fun φ => K_plus φ μw) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun φ => K_plus φ μw) 0 := by
      unfold K_plus
      fun_prop (disch := norm_num)
    have hz : K_plus 0 μw = 1 := by norm_num [K_plus]
    rw [← hz]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun φ => β * K_plus φ μw) (𝓝[>] (0 : ℝ)) (𝓝 β) := by
    simpa using (tendsto_const_nhds (x := β)).mul hk
  have he := (ha.neg.mul_const H).rexp
  have hq := ((continuous_expQuot_rate H).tendsto β).comp ha
  have hw : Tendsto (fun φ => cw / (μw * K_plus φ μw)) (𝓝[>] (0 : ℝ)) (𝓝 (cw / μw)) := by
    have hd : Tendsto (fun φ => μw * K_plus φ μw) (𝓝[>] (0 : ℝ)) (𝓝 μw) := by
      simpa using (tendsto_const_nhds (x := μw)).mul hk
    exact tendsto_const_nhds.div hd hμ.ne'
  exact ((tendsto_const_nhds.mul he).add (tendsto_const_nhds.mul hq)).sub
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub he)).mul
      ((corollary_1_2_tresca_correction μw c).add hw))

end GranularArching
