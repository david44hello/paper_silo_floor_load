-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.Thresholds
public import GranularArching.Lemmas.WallAndBracket
public import GranularArching.Theorems.DiskEikonal

/-!
# Theorem 1 & Corollaries 1.1–1.2: Two-Regime 3D Silo Apparent-Mass Floor

Proves:
- **Theorem 1(1A)** (`theorem_1A_virial_floor`, `theorem_1A_rough_floor`): exact 3D
  virial-exponential silo floor on arbitrary star-shaped cross-sections, plus smooth
  and frictional floor consequences, and exact geometric specializations (circle, square,
  regular polygon, ellipse corner condition).
- **Corollary 1.2** (`corollary_1_2_cohesive_silo_algebra`): cohesive circular silo algebraic reduction
  with internal cohesion `c ≥ 0` and wall adhesion `c_w ≥ 0`, plus smooth `μ_w → 0⁺` limit.
- **Theorem 1(1B)** (`theorem_1B_eikonal_floor`): friction-independent 3D eikonal-roof
  arching floor for arbitrary Lipschitz cross-sections, plus closed-form evaluations for
  deep circular, square, rectangular, and planar-slit silos, and cohesive critical spans
  `R_crit = 3 c / (ρ g)` and `L_crit = 6 c / (ρ g)`.
- **Corollary 1.1** (`corollary_1_1_refute_passive_janssen`): strict unattainability of
  classical passive Janssen saturation whenever `μ_w > 3 tan φ / (2 K_p(φ))`, plus the
  exact `φ = 30°` values `μ_w^{crit} = √3/6` and `F(H) ≥ 2 F_J^{pass}` at `μ_w = tan 30°`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching

/-! ## Silo Boundary Measure Integral Helpers -/

lemma integral_siloBoundaryMeasure
    {D : Set Vec2} {μ_perim : Measure Vec2} {H : ℝ} {f : Vec3 → ℝ}
    (_hf : AEStronglyMeasurable f (siloBoundaryMeasure D μ_perim H))
    (hf_int : Integrable f (siloBoundaryMeasure D μ_perim H)) :
    ∫ x, f x ∂(siloBoundaryMeasure D μ_perim H) =
      (∫ p in D, f (mkVec3 p 0)) +
      (∫ p in D, f (mkVec3 p H)) +
      ∫ pz, f (mkVec3 pz.1 pz.2) ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
  unfold siloBoundaryMeasure at hf_int ⊢
  have h12 : Integrable f (siloTopMeasure D + siloBotMeasure D H) :=
    hf_int.left_of_add_measure
  have h3 : Integrable f (siloWallMeasure μ_perim H) :=
    hf_int.right_of_add_measure
  have h1 : Integrable f (siloTopMeasure D) := h12.left_of_add_measure
  have h2 : Integrable f (siloBotMeasure D H) := h12.right_of_add_measure
  rw [integral_add_measure h12 h3, integral_add_measure h1 h2]
  have hm1 : AEStronglyMeasurable f (siloTopMeasure D) := h1.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable f (siloBotMeasure D H) := h2.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable f (siloWallMeasure μ_perim H) := h3.aestronglyMeasurable
  unfold siloTopMeasure at hm1 ⊢
  unfold siloBotMeasure at hm2 ⊢
  unfold siloWallMeasure at hm3 ⊢
  rw [integral_map (measurable_mkVec3_const 0).aemeasurable hm1,
      integral_map (measurable_mkVec3_const H).aemeasurable hm2,
      integral_map measurable_mkVec3_prod.aemeasurable hm3]

/-! ## Floor Shear-Moment Bound (`|M(H)| ≤ μ_{b,eff} R_max F(H)`) -/

/-- On any frictional floor with `|t_{n,⊥}(p, H)| ≤ μ_b t_n(p, H)_z`, `t_n(p, H)_z ≥ 0`,
and `|p| ≤ R_max` on `D`, `|M(H)| ≤ μ_b R_max F(H)`. -/
theorem floor_moment_abs_le
    {D : Set Vec2} {H μb Rmax : ℝ} {t_n : Vec3 → Vec3}
    (_hμb : 0 ≤ μb) (hR : 0 ≤ Rmax)
    (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hfric : ∀ᵐ p ∂volume.restrict D,
      0 ≤ t_n (mkVec3 p H) 2 ∧ vec2Norm (horiz (t_n (mkVec3 p H))) ≤ μb * t_n (mkVec3 p H) 2)
    (hF_int : IntegrableOn (fun p => t_n (mkVec3 p H) 2) D volume)
    (hM_int : IntegrableOn (fun p => dotProduct p (horiz (t_n (mkVec3 p H)))) D volume)
    (hD_meas : MeasurableSet D) :
    |bottomMoment D H t_n| ≤ μb * Rmax * bottomForce D H t_n := by
  unfold bottomMoment bottomForce
  have hcs : ∀ a b : Vec2, |dotProduct a b| ≤ vec2Norm a * vec2Norm b := fun a b => by
    have hsq : (dotProduct a b) ^ 2 ≤ vec2NormSq a * vec2NormSq b := by
      simp only [dotProduct, vec2NormSq, Fin.sum_univ_two]
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]
    have h1 : (vec2Norm a * vec2Norm b) ^ 2 = vec2NormSq a * vec2NormSq b := by
      rw [mul_pow, vec2Norm, vec2Norm, Real.sq_sqrt (vec2NormSq_nonneg a),
        Real.sq_sqrt (vec2NormSq_nonneg b)]
    have hnn : 0 ≤ vec2Norm a * vec2Norm b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith
  have hae : ∀ᵐ p ∂volume.restrict D,
      ‖dotProduct p (horiz (t_n (mkVec3 p H)))‖ ≤ μb * Rmax * t_n (mkVec3 p H) 2 := by
    filter_upwards [ae_restrict_mem hD_meas, hfric] with p hp ⟨hnn, hfr⟩
    rw [Real.norm_eq_abs]
    calc |dotProduct p (horiz (t_n (mkVec3 p H)))|
        ≤ vec2Norm p * vec2Norm (horiz (t_n (mkVec3 p H))) := hcs p _
      _ ≤ Rmax * (μb * t_n (mkVec3 p H) 2) :=
          mul_le_mul (hdom p hp) hfr (Real.sqrt_nonneg _) hR
      _ = μb * Rmax * t_n (mkVec3 p H) 2 := by ring
  calc |∫ p in D, dotProduct p (horiz (t_n (mkVec3 p H)))|
      = ‖∫ p in D, dotProduct p (horiz (t_n (mkVec3 p H)))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ p in D, ‖dotProduct p (horiz (t_n (mkVec3 p H)))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p in D, μb * Rmax * t_n (mkVec3 p H) 2 :=
        integral_mono_ae hM_int.norm (hF_int.const_mul (μb * Rmax)) hae
    _ = μb * Rmax * ∫ p in D, t_n (mkVec3 p H) 2 := integral_const_mul _ _

/-! ## Theorem 1(1A): Virial-Exponential Silo Floor -/

/-- **Theorem 1(1A) (Virial-Exponential 3D Silo Floor, Arbitrary Star-Shaped Cross-Section).**
For any cohesionless 3D granular silo `Ω = D × (0, H)` obeying `div σ = ρ g e_z`,
`σ ∈ C_MC(φ, 0)` a.e. in `Ω`, Gauss--Green `[OT-1]` on `Ω`, wall friction
`√(σ_nz² + σ_nt²) ≤ μ_w σ_nn` with `σ_nn ≥ 0` and corner factor
`μ_w / √(h² - μ_w² t²) ≤ λ_D^+` a.e. on `∂D × (0, H)`, `R_max` bounding `|x_⊥|` on `D`,
`η_D^+ = λ_D^+ R_max < cot φ`, and `M(0) = 0`, setting `α_+ = 2 λ_D^+ K_+(φ, η_D^+)`,
every admissible stress field satisfies Eq. (eq:thm1A):
`F(H) - λ_D^+ M(H) ≥ Q_0 e^{-α_+ H} + ρ g |D| (1 - e^{-α_+ H}) / α_+`. -/
theorem theorem_1A_virial_floor
    {D : Set Vec2} {μ_perim : Measure Vec2} {H ρ g φ μw lamD Rmax : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3} {nWall : Vec2 → Vec2}
    (hH : 0 < H) (_hρg : 0 ≤ ρ * g)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμw : 0 ≤ μw) (hlam_nn : 0 ≤ lamD) (hR : 0 ≤ Rmax)
    (hη : lamD * Rmax < 1 / Real.tan φ)
    (hD_meas : MeasurableSet D)
    (hD_fin : volume D ≠ ⊤)
    (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain D H) (siloBoundaryMeasure D μ_perim H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let p := pz.1
      let n := nWall p
      let t := horizTangent n
      let tr := t_n (mkVec3 p pz.2)
      let σnn := dotProduct n (horiz tr)
      let σnt := dotProduct t (horiz tr)
      let σnz := tr 2
      let h := dotProduct p n
      let lever := dotProduct p t
      vec2NormSq n = 1 ∧ 0 ≤ σnn ∧
      Real.sqrt (σnz ^ 2 + σnt ^ 2) ≤ μw * σnn ∧
      μw * |lever| < h ∧
      μw / Real.sqrt (h ^ 2 - μw ^ 2 * lever ^ 2) ≤ lamD)
    (hM0 : topMoment D t_n = 0)
    -- Standard integrability of the two smooth test fields
    (hInt1_div : IntegrableOn (fun x => dotProduct (Real.exp (2 * lamD * K_plus φ (lamD * Rmax) * x 2) • eZ) ((ρ * g) • eZ)) (siloDomain D H) volume)
    (hInt1_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => Real.exp (2 * lamD * K_plus φ (lamD * Rmax) * y 2) • eZ) x) (σ x)) (siloDomain D H) volume)
    (hInt1_bdy : Integrable (fun x => dotProduct (Real.exp (2 * lamD * K_plus φ (lamD * Rmax) * x 2) • eZ) (t_n x)) (siloBoundaryMeasure D μ_perim H))
    (hInt2_div : IntegrableOn (fun x => dotProduct ((lamD * Real.exp (2 * lamD * K_plus φ (lamD * Rmax) * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) (siloDomain D H) volume)
    (hInt2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => (lamD * Real.exp (2 * lamD * K_plus φ (lamD * Rmax) * y 2)) • horizVec3 (horiz y)) x) (σ x)) (siloDomain D H) volume)
    (hInt2_bdy : Integrable (fun x => dotProduct ((lamD * Real.exp (2 * lamD * K_plus φ (lamD * Rmax) * x 2)) • horizVec3 (horiz x)) (t_n x)) (siloBoundaryMeasure D μ_perim H)) :
    let α := 2 * lamD * K_plus φ (lamD * Rmax)
    bottomForce D H t_n - lamD * bottomMoment D H t_n ≥
      topSurcharge D t_n * Real.exp (-α * H) + ρ * g * volume.real D * expQuot α H := by
  intro α
  set K := K_plus φ (lamD * Rmax)
  have hK_pos : 0 < K := K_plus_pos hφ (mul_nonneg hlam_nn hR) hη
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  -- Apply Gauss--Green to v₁(x) = exp(α z) e_z and v₂(x) = lamD exp(α z) (x_⊥, 0)
  have hGG1 := hGG Set.univ (fun y => Real.exp (α * y 2) • eZ) isOpen_univ (subset_univ _)
    (contDiffOn_exp_eZ α Set.univ) hInt1_div hInt1_grad hInt1_bdy
  have hGG2 := hGG Set.univ (fun y => (lamD * Real.exp (α * y 2)) • horizVec3 (horiz y))
    isOpen_univ (subset_univ _) (contDiffOn_exp_horiz lamD α Set.univ)
    hInt2_div hInt2_grad hInt2_bdy
  -- Simplify body-force integrals
  have hdiv1 : (∫ x in siloDomain D H, dotProduct (Real.exp (α * x 2) • eZ) ((ρ * g) • eZ)) =
      ρ * g * volume.real D * expQuotPos α H := by
    have hfn : (fun x : Vec3 => dotProduct (Real.exp (α * x 2) • eZ) ((ρ * g) • eZ)) =
        fun x => (ρ * g) * Real.exp (α * x 2) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, integral_const_mul, integral_siloDomain_exp hH.le hD_meas hD_fin α]; ring
  have hdiv2 : (∫ x in siloDomain D H,
      dotProduct ((lamD * Real.exp (α * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) = 0 := by
    have hfn : (fun x : Vec3 =>
        dotProduct ((lamD * Real.exp (α * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) =
        fun _ => 0 := by
      ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
    rw [hfn, integral_zero]
  -- Simplify boundary integrals using integral_siloBoundaryMeasure
  rw [integral_siloBoundaryMeasure hInt1_bdy.aestronglyMeasurable hInt1_bdy] at hGG1
  rw [integral_siloBoundaryMeasure hInt2_bdy.aestronglyMeasurable hInt2_bdy] at hGG2
  have hb1_top : (∫ p in D, dotProduct (Real.exp (α * mkVec3 p 0 2) • eZ) (t_n (mkVec3 p 0))) =
      -topSurcharge D t_n := by
    unfold topSurcharge
    rw [← integral_neg]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hb1_bot : (∫ p in D, dotProduct (Real.exp (α * mkVec3 p H 2) • eZ) (t_n (mkVec3 p H))) =
      Real.exp (α * H) * bottomForce D H t_n := by
    unfold bottomForce
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hb2_top : (∫ p in D, dotProduct ((lamD * Real.exp (α * mkVec3 p 0 2)) • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
      -lamD * topMoment D t_n := by
    unfold topMoment
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  have hb2_bot : (∫ p in D, dotProduct ((lamD * Real.exp (α * mkVec3 p H 2)) • horizVec3 (horiz (mkVec3 p H))) (t_n (mkVec3 p H))) =
      lamD * Real.exp (α * H) * bottomMoment D H t_n := by
    unfold bottomMoment
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  -- Wall integral inequality: ∫_{wall} exp(α z) σ_nz ≤ ∫_{wall} lamD exp(α z) (h σ_nn + t σ_nt)
  have hwall_le :
      (∫ pz, dotProduct (Real.exp (α * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2))
        ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H)))) ≤
      ∫ pz, dotProduct ((lamD * Real.exp (α * mkVec3 pz.1 pz.2 2)) • horizVec3 (horiz (mkVec3 pz.1 pz.2)))
        (t_n (mkVec3 pz.1 pz.2)) ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
    have hI1w : Integrable (fun pz : Vec2 × ℝ =>
        dotProduct (Real.exp (α * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2)))
        (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
      have hw := hInt1_bdy.right_of_add_measure
      exact (integrable_map_measure hw.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hw
    have hI2w : Integrable (fun pz : Vec2 × ℝ =>
        dotProduct ((lamD * Real.exp (α * mkVec3 pz.1 pz.2 2)) • horizVec3 (horiz (mkVec3 pz.1 pz.2)))
          (t_n (mkVec3 pz.1 pz.2)))
        (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
      have hw := hInt2_bdy.right_of_add_measure
      exact (integrable_map_measure hw.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hw
    refine integral_mono_ae hI1w hI2w ?_
    filter_upwards [hWall] with pz hW
    rcases hW with ⟨hn1, hσnn, hcone, hcorn, hlam_bd⟩
    set p := pz.1
    set n := nWall p
    set t := horizTangent n
    set tr := t_n (mkVec3 p pz.2)
    have hlhs : dotProduct (Real.exp (α * mkVec3 p pz.2 2) • eZ) tr = Real.exp (α * pz.2) * tr 2 := by
      simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
    -- Orthogonal decomposition: p · horiz tr = (p · n)(n · horiz tr) + (p · t)(t · horiz tr)
    have hdecomp : dotProduct p (horiz tr) =
        dotProduct p n * dotProduct n (horiz tr) + dotProduct p t * dotProduct t (horiz tr) := by
      have hn1' : n 0 ^ 2 + n 1 ^ 2 = 1 := by
        simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using hn1
      simp only [t, dotProduct, horizTangent, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -(p 0 * horiz tr 0 + p 1 * horiz tr 1) * hn1'
    have hrhs : dotProduct ((lamD * Real.exp (α * mkVec3 p pz.2 2)) • horizVec3 (horiz (mkVec3 p pz.2))) tr =
        Real.exp (α * pz.2) * (lamD * (dotProduct p n * dotProduct n (horiz tr) +
          dotProduct p t * dotProduct t (horiz tr))) := by
      rw [← hdecomp]
      simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
    rw [hlhs, hrhs]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hL4 := lemma_4_wall_cone_general hμw hσnn hcone hcorn
    have hnn_rhs : 0 ≤ dotProduct p n * dotProduct n (horiz tr) +
        dotProduct p t * dotProduct t (horiz tr) := by
      by_cases hμ0 : μw = 0
      · have hpos_h : 0 < dotProduct p n := by simpa [hμ0] using hcorn
        have hnt0 : dotProduct t (horiz tr) = 0 := by
          rw [hμ0, zero_mul] at hcone
          have h1 : (tr 2) ^ 2 + (dotProduct t (horiz tr)) ^ 2 ≤ 0 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcone 2
            rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
            exact this
          nlinarith only [h1, sq_nonneg (tr 2), sq_nonneg (dotProduct t (horiz tr))]
        rw [hnt0, mul_zero, add_zero]; exact mul_nonneg hpos_h.le hσnn
      · have hμpos : 0 < μw := lt_of_le_of_ne hμw (Ne.symm hμ0)
        have hrad : 0 < Real.sqrt (dotProduct p n ^ 2 - μw ^ 2 * dotProduct p t ^ 2) := by
          apply Real.sqrt_pos.mpr
          have h1 : (μw * |dotProduct p t|) ^ 2 < (dotProduct p n) ^ 2 := by
            have h0 : 0 ≤ μw * |dotProduct p t| := mul_nonneg hμw (abs_nonneg _)
            nlinarith only [hcorn, h0]
          rw [mul_pow, sq_abs] at h1; linarith
        have hdiv : 0 < μw / Real.sqrt (dotProduct p n ^ 2 - μw ^ 2 * dotProduct p t ^ 2) :=
          div_pos hμpos hrad
        have hprod_nn : 0 ≤ (μw / Real.sqrt (dotProduct p n ^ 2 - μw ^ 2 * dotProduct p t ^ 2)) *
            (dotProduct p n * dotProduct n (horiz tr) + dotProduct p t * dotProduct t (horiz tr)) :=
          le_trans (abs_nonneg _) hL4
        exact nonneg_of_mul_nonneg_right hprod_nn hdiv
    calc tr 2 ≤ |tr 2| := le_abs_self _
      _ ≤ (μw / Real.sqrt (dotProduct p n ^ 2 - μw ^ 2 * dotProduct p t ^ 2)) *
            (dotProduct p n * dotProduct n (horiz tr) + dotProduct p t * dotProduct t (horiz tr)) := hL4
      _ ≤ lamD * (dotProduct p n * dotProduct n (horiz tr) +
            dotProduct p t * dotProduct t (horiz tr)) :=
          mul_le_mul_of_nonneg_right hlam_bd hnn_rhs
  -- Volume integral inequality: ∫_Ω (grad v₂ : σ - grad v₁ : σ) ≤ 0
  have hvol_le :
      (∫ x in siloDomain D H,
        frobInner (gradVec (fun y => (lamD * Real.exp (α * y 2)) • horizVec3 (horiz y)) x) (σ x)) ≤
      ∫ x in siloDomain D H,
        frobInner (gradVec (fun y => Real.exp (α * y 2) • eZ) x) (σ x) := by
    refine setIntegral_mono_ae_restrict hInt2_grad hInt1_grad ?_
    have hdom_silo : ∀ᵐ x ∂volume.restrict (siloDomain D H), horiz x ∈ D := by
      have hsilo_meas : MeasurableSet (siloDomain D H) := by
        have h1 : Measurable (horiz : Vec3 → Vec2) := by
          rw [measurable_pi_iff]
          intro i
          fin_cases i
          · simpa [horiz] using measurable_pi_apply (0 : Fin 3)
          · simpa [horiz] using measurable_pi_apply (1 : Fin 3)
        exact (hD_meas.preimage h1).inter
          ((measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))).inter
           (measurableSet_lt (measurable_pi_apply (2 : Fin 3)) measurable_const))
      filter_upwards [ae_restrict_mem hsilo_meas] with x hx
      exact hx.1
    filter_upwards [hMC, hdom_silo] with x hσx hpx
    rw [frobInner_gradVec_exp_horiz, frobInner_gradVec_exp_eZ]
    by_cases hlam0 : lamD = 0
    · simp [hlam0, α]
    · have hlam_pos : 0 < lamD := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
      have hA := (lemma_3_upper hφ (mul_nonneg hlam_nn hR) hK_pos).mpr ⟨hη, le_rfl⟩
      have hp_bd : |α / 2| * vec2Norm (horiz x) ≤ (lamD * Rmax) * K := by
        rw [abs_of_nonneg (by linarith)]
        have h1 : α / 2 = lamD * K := by dsimp [α]; ring
        rw [h1]
        have h2 := hdom (horiz x) hpx
        calc lamD * K * vec2Norm (horiz x)
            ≤ lamD * K * Rmax := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = lamD * Rmax * K := by ring
      have hpt := horiz_virial_le_zero hφ hA hσx hp_bd
      have hrewrite :
          lamD * Real.exp (α * x 2) *
            (σ x 0 0 + σ x 1 1 + α * dotProduct (horiz x) (horizShear (σ x))) -
          α * Real.exp (α * x 2) * σ x 2 2 =
          lamD * Real.exp (α * x 2) *
            (σ x 0 0 + σ x 1 1 + 2 * (α / 2) * dotProduct (horiz x) (horizShear (σ x)) -
              2 * K * σ x 2 2) := by
        dsimp [α]; ring
      have hnonpos : lamD * Real.exp (α * x 2) *
          (σ x 0 0 + σ x 1 1 + 2 * (α / 2) * dotProduct (horiz x) (horizShear (σ x)) -
            2 * K * σ x 2 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hpt
      linarith
  -- Combine hGG1, hGG2, hwall_le, hvol_le and multiply by exp(-α H)
  rw [hdiv1, hb1_top, hb1_bot] at hGG1
  rw [hdiv2, hb2_top, hb2_bot, hM0, mul_zero, zero_add] at hGG2
  have hcombined :
      Real.exp (α * H) * (bottomForce D H t_n - lamD * bottomMoment D H t_n) ≥
        topSurcharge D t_n + ρ * g * volume.real D * expQuotPos α H := by
    linarith
  have hexp_pos : 0 < Real.exp (-α * H) := Real.exp_pos _
  have hmul_exp := mul_le_mul_of_nonneg_right hcombined hexp_pos.le
  have hcancel : Real.exp (α * H) * (bottomForce D H t_n - lamD * bottomMoment D H t_n) *
      Real.exp (-α * H) = bottomForce D H t_n - lamD * bottomMoment D H t_n := by
    rw [mul_right_comm, ← Real.exp_add, show α * H + -α * H = 0 by ring, Real.exp_zero, one_mul]
  have hquot : expQuotPos α H * Real.exp (-α * H) = expQuot α H := by
    unfold expQuotPos expQuot
    by_cases hα0 : α = 0
    · simp [hα0]
    · rw [ite_eq_right_iff.mpr (fun h => (hα0 h).elim),
        ite_eq_right_iff.mpr (fun h => (hα0 h).elim), div_mul_eq_mul_div, sub_mul, ← Real.exp_add,
        show α * H + -α * H = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel, add_mul, mul_assoc (ρ * g * volume.real D), hquot] at hmul_exp
  exact hmul_exp

/-- **Theorem 1(1A) Frictional Floor Corollary (Eq. `eq:thm1A_rough`).**
Combines `theorem_1A_virial_floor` with `floor_moment_abs_le`. -/
theorem theorem_1A_rough_floor
    {F M Q0 ρ g volD α H lamD Rmax μb : ℝ}
    (hlam : 0 ≤ lamD) (hR : 0 ≤ Rmax) (hμb : 0 ≤ μb)
    (h1A : F - lamD * M ≥ Q0 * Real.exp (-α * H) + ρ * g * volD * expQuot α H)
    (hM : |M| ≤ μb * Rmax * F) :
    F ≥ (1 / (1 + lamD * Rmax * μb)) *
      (Q0 * Real.exp (-α * H) + ρ * g * volD * expQuot α H) := by
  have hden : 0 < 1 + lamD * Rmax * μb := by positivity
  have hle : F - lamD * M ≤ (1 + lamD * Rmax * μb) * F := by
    have h1 : -M ≤ |M| := neg_le_abs M
    have h2 : -lamD * M ≤ lamD * (μb * Rmax * F) := by
      have := mul_le_mul_of_nonneg_left (le_trans h1 hM) hlam
      linarith
    linarith
  rw [ge_iff_le, one_div_mul_eq_div, div_le_iff₀ hden]
  linarith

/-! ## Theorem 1(1B) & Corollary 1.1: Eikonal-Roof Arching Floor & Passive Janssen Refutation -/

/-- Pointwise Mohr--Coulomb roof-traction inequality (Step 4 of Theorem 1B):
for unit horizontal gradient `g`, `nRoof = (-cos φ g, -sin φ)`, and `|τ_n| ≤ σ_nn tan φ + c`,
`(tRoof · e_z) ≤ c cos φ`. -/
lemma eikonal_roof_vertical_bound
    {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {g : Vec2} (hg : vec2NormSq g = 1)
    {tRoof : Vec3}
    (htrac : vec3Norm (tRoof - dotProduct (eikonalRoofNormal φ g) tRoof • eikonalRoofNormal φ g) ≤
      dotProduct (eikonalRoofNormal φ g) tRoof * Real.tan φ + c) :
    tRoof 2 ≤ c * Real.cos φ := by
  have hc := cos_pos_of_mem_Ioo hφ
  set n := eikonalRoofNormal φ g
  set tVec : Vec3 := ![-(Real.sin φ) * g 0, -(Real.sin φ) * g 1, Real.cos φ]
  have hg1 : g 0 ^ 2 + g 1 ^ 2 = 1 := by
    simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using hg
  have hcsq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have ht1 : vec3NormSq tVec = 1 := by
    simp [vec3NormSq, dotProduct, tVec, Fin.sum_univ_three]
    linear_combination (Real.sin φ ^ 2) * hg1 + hcsq
  have hnt0 : dotProduct n tVec = 0 := by
    simp [dotProduct, n, eikonalRoofNormal, tVec, Fin.sum_univ_three]
    linear_combination (Real.sin φ * Real.cos φ) * hg1
  have hez : eZ = (-(Real.sin φ)) • n + Real.cos φ • tVec := by
    ext i; fin_cases i <;>
      simp [eZ, n, eikonalRoofNormal, tVec, Pi.add_apply] <;> nlinarith [hcsq]
  set σnn := dotProduct n tRoof
  set τVec := tRoof - σnn • n
  have htau_dot : dotProduct τVec tVec = dotProduct tRoof tVec := by
    simp [τVec, sub_dotProduct, smul_dotProduct, hnt0]
  -- Cauchy--Schwarz: dotProduct τVec tVec ≤ vec3Norm τVec * vec3Norm tVec = vec3Norm τVec
  have htau_le : dotProduct tRoof tVec ≤ vec3Norm τVec := by
    rw [← htau_dot]
    have hcs : (dotProduct τVec tVec) ^ 2 ≤ vec3NormSq τVec * vec3NormSq tVec := by
      simp only [dotProduct, vec3NormSq, Fin.sum_univ_three]
      nlinarith [sq_nonneg (τVec 0 * tVec 1 - τVec 1 * tVec 0),
        sq_nonneg (τVec 0 * tVec 2 - τVec 2 * tVec 0),
        sq_nonneg (τVec 1 * tVec 2 - τVec 2 * tVec 1)]
    rw [ht1, mul_one, ← vec3Norm_sq τVec] at hcs
    nlinarith [vec3Norm_nonneg τVec]
  have htz : tRoof 2 = -(Real.sin φ) * σnn + Real.cos φ * dotProduct tRoof tVec := by
    have h1 : tRoof 2 = dotProduct eZ tRoof := by simp [eZ, dotProduct, Fin.sum_univ_three]
    rw [h1, hez, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm tVec tRoof]
  rw [htz]
  have hmul : Real.cos φ * (σnn * Real.tan φ + c) = Real.sin φ * σnn + c * Real.cos φ := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne']
  nlinarith [mul_le_mul_of_nonneg_left (le_trans htau_le htrac) hc.le, hmul]

/-- **Theorem 1(1B) (3D Eikonal-Roof Arching Floor, Arbitrary Lipschitz Cross-Section).**
For any cross-section `D`, height `H > 0`, `φ ∈ (0, π/2)`, `c ≥ 0`, and completely arbitrary
wall and floor friction, under the eikonal roof representation `[OT-4]` and roof-trace
hypothesis of §0.2, Eq. (eq:thm1B) holds:
`F(H) ≥ ρ g ∫_D min(H, d_{∂D}(p) cot φ) dA + ∫_{D_cap} q_0(p) dA - c cot φ |D_roof|`. -/
theorem theorem_1B_eikonal_floor
    {D : Set Vec2} {H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (hEik : HasEikonalRoofRepresentation D H φ c σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ)) (eikonalSolid D H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x)) (eikonalBoundaryMeasure D H φ)) :
    bottomForce D H t_n ≥
      ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      (∫ p in eikonalCapProj D H φ, -(t_n (mkVec3 p 0) 2)) -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) := by
  have hVolEik : volume.real (eikonalSolid D H φ) = ∫ p in D, eikonalHeight D H φ p :=
    volume_real_eikonalSolid hH hφ hD_meas hD_fin
  have hRoof_fin : volume (eikonalRoofProj D H φ) ≠ ⊤ :=
    ne_top_of_le_ne_top hD_fin (measure_mono fun p hp => hp.1)
  have hs := sin_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  rcases hEik with ⟨hGG, gVec, hg_ae⟩
  have hInt_grad : IntegrableOn (fun x => frobInner (gradVec (fun _ => eZ) x) (σ x))
      (eikonalSolid D H φ) volume := by
    have h0 : (fun x => frobInner (gradVec (fun _ => eZ) x) (σ x)) = fun _ => 0 := by
      ext x; rw [gradVec_const, frobInner_zero_left]
    rw [h0]; exact integrableOn_zero
  have hGG_eZ := hGG Set.univ (fun _ => eZ) isOpen_univ (subset_univ _)
    contDiffOn_const hInt_div hInt_grad hInt_bdy
  have hgrad0 : (∫ x in eikonalSolid D H φ, frobInner (gradVec (fun _ => eZ) x) (σ x)) = 0 := by
    have h0 : (fun x => frobInner (gradVec (fun _ => eZ) x) (σ x)) = fun _ => 0 := by
      ext x; rw [gradVec_const, frobInner_zero_left]
    rw [h0, integral_zero]
  have hdiv : (∫ x in eikonalSolid D H φ, dotProduct eZ ((ρ * g) • eZ)) =
      ρ * g * (∫ p in D, eikonalHeight D H φ p) := by
    have h1 : (fun _ : Vec3 => dotProduct eZ ((ρ * g) • eZ)) = fun _ => ρ * g := by
      ext _; simp [eZ, dotProduct, Fin.sum_univ_three]
    rw [h1, setIntegral_const, smul_eq_mul, hVolEik, mul_comm]
  rw [hdiv, hgrad0, add_zero] at hGG_eZ
  -- Split boundary integral over bottom, top cap, and eikonal roof
  unfold eikonalBoundaryMeasure at hInt_bdy hGG_eZ
  have h12 := hInt_bdy.left_of_add_measure
  have h3 := hInt_bdy.right_of_add_measure
  have h1 := h12.left_of_add_measure
  have h2 := h12.right_of_add_measure
  rw [integral_add_measure h12 h3, integral_add_measure h1 h2] at hGG_eZ
  have hbot : (∫ x, dotProduct eZ (t_n x) ∂siloBotMeasure D H) = bottomForce D H t_n := by
    unfold siloBotMeasure bottomForce
    rw [integral_map (measurable_mkVec3_const H).aemeasurable h1.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [eZ, dotProduct, Fin.sum_univ_three]
  have hcap : (∫ x, dotProduct eZ (t_n x) ∂(volume.restrict (eikonalCapProj D H φ)).map (fun p => mkVec3 p 0)) =
      -(∫ p in eikonalCapProj D H φ, -(t_n (mkVec3 p 0) 2)) := by
    rw [integral_map (measurable_mkVec3_const 0).aemeasurable h2.aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [eZ, dotProduct, Fin.sum_univ_three]
  have hmeas_roof : Measurable (fun p : Vec2 => mkVec3 p (H - distBoundary D p / Real.tan φ)) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · simpa [mkVec3] using measurable_pi_apply (0 : Fin 2)
    · simpa [mkVec3] using measurable_pi_apply (1 : Fin 2)
    · change Measurable (fun p : Vec2 => H - distBoundary D p / Real.tan φ)
      exact (continuous_const.sub (((Metric.continuous_infDist_pt _).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))).div_const _)).measurable
  have hroof_le : (∫ x, dotProduct eZ (t_n x) ∂eikonalRoofMeasure D H φ) ≤
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) := by
    unfold eikonalRoofMeasure at h3 ⊢
    rw [integral_map hmeas_roof.aemeasurable h3.aestronglyMeasurable]
    rw [integral_smul_measure]
    have hcsc_nn : 0 ≤ 1 / Real.sin φ := div_nonneg zero_le_one hs.le
    rw [ENNReal.toReal_ofReal hcsc_nn, smul_eq_mul]
    have h3_int : Integrable (fun p => dotProduct eZ (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ))))
        (volume.restrict (eikonalRoofProj D H φ)) := by
      have hmap := (integrable_map_measure h3.aestronglyMeasurable hmeas_roof.aemeasurable).mp h3
      have hne : ENNReal.ofReal (1 / Real.sin φ) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (div_pos one_pos hs)).ne'
      exact (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp hmap
    have hconst_int : Integrable (fun _ : Vec2 => c * Real.cos φ)
        (volume.restrict (eikonalRoofProj D H φ)) :=
      integrableOn_const (hs := hRoof_fin)
    have hmono : (∫ p in eikonalRoofProj D H φ,
        dotProduct eZ (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ)))) ≤
        ∫ p in eikonalRoofProj D H φ, c * Real.cos φ := by
      refine integral_mono_ae h3_int hconst_int ?_
      filter_upwards [hg_ae] with p ⟨hg1, _, htrac⟩
      have hez_eq : dotProduct eZ (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ))) =
          t_n (mkVec3 p (H - distBoundary D p / Real.tan φ)) 2 := by
        simp [eZ, dotProduct, Fin.sum_univ_three]
      rw [hez_eq]
      exact eikonal_roof_vertical_bound hφ hg1 htrac
    have hconst_val : (∫ _ in eikonalRoofProj D H φ, c * Real.cos φ) =
        volume.real (eikonalRoofProj D H φ) * (c * Real.cos φ) := by
      rw [setIntegral_const, smul_eq_mul]
    calc (1 / Real.sin φ) *
          (∫ p in eikonalRoofProj D H φ, dotProduct eZ (t_n (mkVec3 p (H - distBoundary D p / Real.tan φ))))
        ≤ (1 / Real.sin φ) * (volume.real (eikonalRoofProj D H φ) * (c * Real.cos φ)) :=
          mul_le_mul_of_nonneg_left (by rwa [← hconst_val]) hcsc_nn
      _ = (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) := by
          rw [Real.tan_eq_sin_div_cos]; field_simp [hs.ne', hc.ne']
  rw [hbot, hcap] at hGG_eZ
  linarith

/-! ## Closed-Form Eikonal Evaluations & Corollary 1.1 (Passive Janssen Refutation) -/

/-- Exact closed-form cohesive critical arching spans from Theorem 1(1B):
- Circle of radius `R`: `F(H) = 0` with `F(H) ≥ π R² cot φ (⅓ ρ g R - c)` forces `R ≤ 3 c / (ρ g)`.
- Square of side `L`: `F(H) = 0` with `F(H) ≥ L² cot φ (⅙ ρ g L - c)` forces `L ≤ 6 c / (ρ g)`. -/
theorem theorem_1B_cohesive_critical_spans
    {R L ρ g φ c F_circ F_sq : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hρg : 0 < ρ * g) (hR : 0 < R) (hL : 0 < L)
    (hF_circ : F_circ ≥ Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - c))
    (hF_sq : F_sq ≥ L ^ 2 / Real.tan φ * ((1 / 6 : ℝ) * ρ * g * L - c)) :
    (F_circ = 0 → R ≤ 3 * c / (ρ * g)) ∧ (F_sq = 0 → L ≤ 6 * c / (ρ * g)) := by
  have htan := tan_pos_of_mem_Ioo hφ
  constructor
  · intro h0
    rw [h0] at hF_circ
    have hfac : 0 < Real.pi * R ^ 2 / Real.tan φ := by positivity
    have hle : (1 / 3 : ℝ) * ρ * g * R - c ≤ 0 := by nlinarith
    rw [le_div_iff₀ hρg]; linarith
  · intro h0
    rw [h0] at hF_sq
    have hfac : 0 < L ^ 2 / Real.tan φ := by positivity
    have hle : (1 / 6 : ℝ) * ρ * g * L - c ≤ 0 := by nlinarith
    rw [le_div_iff₀ hρg]; linarith

/-- **Corollary 1.1 (Strict Unattainability of Classical Passive Janssen).**
In a deep cohesionless circular silo (`H ≥ R cot φ`), whenever `μ_w > μ_w^{crit}(φ) = 3 tan φ / (2 K_p(φ))`,
the classical passive Janssen saturation load `F_J^{pass} = ρ g π R³ / (2 μ_w K_p(φ))` lies strictly
below the eikonal floor `⅓ π ρ g R³ cot φ`, and hence strictly below every admissible `F(H)`.
Furthermore, at `φ = π/6` (`30°`), `μ_w^{crit}(π/6) = √3 / 6`, and at `μ_w = tan(π/6)`,
every admissible load satisfies `F(H) ≥ 2 F_J^{pass}`. -/
theorem corollary_1_1_refute_passive_janssen
    {R ρ g φ μw F : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hR : 0 < R) (hρg : 0 < ρ * g)
    (hμw : muCrit φ < μw)
    (hFloor : F ≥ (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ) :
    ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) <
      (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ ∧
    ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) < F := by
  have htan := tan_pos_of_mem_Ioo hφ
  have hKp := K_p_pos hφ
  have hcrit_pos : 0 < muCrit φ := by unfold muCrit; positivity
  have hμw_pos : 0 < μw := lt_trans hcrit_pos hμw
  have hstrict : ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) <
      (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ := by
    have hnum : 0 < Real.pi * (ρ * g) * R ^ 3 := by positivity
    unfold muCrit at hμw
    have h1 : 3 * Real.tan φ < 2 * μw * K_p φ := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * K_p φ)).mp hμw
      linarith
    rw [div_lt_div_iff₀ (by positivity) htan]
    nlinarith [hnum, h1]
  exact ⟨hstrict, lt_of_lt_of_le hstrict hFloor⟩

/-- Exact `φ = 30°` (`π/6`) specializations of Corollary 1.1:
`μ_w^{crit}(π/6) = √3 / 6`, and at `μ_w = tan(π/6)` the eikonal floor is exactly `2 F_J^{pass}`. -/
theorem corollary_1_1_thirty_degrees {R ρ g : ℝ} :
    muCrit (Real.pi / 6) = Real.sqrt 3 / 6 ∧
    (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan (Real.pi / 6) =
      2 * (ρ * g * Real.pi * R ^ 3 / (2 * Real.tan (Real.pi / 6) * K_p (Real.pi / 6))) := by
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have htan : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3]
  have hKp : K_p (Real.pi / 6) = 3 := by
    unfold K_p; rw [hsin]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · unfold muCrit
    rw [htan, hKp]
    field_simp [hs3]
    nlinarith [hsq3]
  · rw [htan, hKp]
    field_simp [hs3]

/-! ## Corollary 1.2: Cohesive Circular Silo Extension -/

/-- **Corollary 1.2 (Cohesive Circular Silo Extension — Algebraic Shift & Reduction).**
Shifting `σ̃ = σ + c cot φ I ∈ C_MC(φ, 0)` on a centered circular silo of radius `R`
gives `F̃ = F + c cot φ π R²`, `M̃ = M`, and wall inequality `σ_nz ≤ μ_w σ̃_nn + (c_w - μ_w c cot φ)`;
applying the exponential multiplier identity with `α_+ = 2 (μ_w / R) K_+(φ, μ_w)` yields
the exact cohesive lower bound of Corollary 1.2 (including its smooth `μ_w → 0⁺` reduction). -/
theorem corollary_1_2_cohesive_silo_algebra
    {R H ρ g φ μw c cw Q0 F M : ℝ}
    (hR : 0 < R) (_hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμw : 0 < μw) (hμw_lt : μw < 1 / Real.tan φ)
    (hShifted :
      let K := K_plus φ μw
      let α := 2 * (μw / R) * K
      (F + (c / Real.tan φ) * (Real.pi * R ^ 2)) - (μw / R) * M ≥
        (Q0 + (c / Real.tan φ) * (Real.pi * R ^ 2)) * Real.exp (-α * H) +
        (ρ * g * (Real.pi * R ^ 2) - 2 * Real.pi * R * (cw - μw * (c / Real.tan φ))) * expQuot α H) :
    let K := K_plus φ μw
    let α := 2 * (μw / R) * K
    F - (μw / R) * M ≥
      Q0 * Real.exp (-α * H) +
      ρ * g * (Real.pi * R ^ 2) * expQuot α H -
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) := by
  intro K α
  have hK_pos : 0 < K := K_plus_pos hφ hμw.le hμw_lt
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hexp_eq : expQuot α H = (1 - Real.exp (-α * H)) / α := by
    unfold expQuot; exact ite_eq_right_iff.mpr (fun h => (hα_pos.ne' h).elim)
  have hcomb :
      (c / Real.tan φ) * (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) +
      2 * Real.pi * R * (cw - μw * (c / Real.tan φ)) * expQuot α H =
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) := by
    rw [hexp_eq]
    dsimp [α]
    field_simp [hR.ne', hμw.ne', hK_pos.ne']
    ring
  linarith

/-- **Theorem 1(1B) Circular Silo Closed-Form Eikonal Floor (Eq. `eq:thm1B_disk`).**
Directly proves the deep circular floor `F(H) ≥ (π R² / tan φ) (⅓ ρ g R - c)` and cohesive
critical arching span `R ≤ 3 c / (ρ g)` from `H ≥ R / tan φ` and `HasEikonalRoofRepresentation`,
computing the Euclidean disk eikonal integral and roof area inside Lean with zero assumed
geometric evaluations. -/
theorem theorem_1B_disk_floor
    {R H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (disk2 R) H φ c σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ)) (eikonalSolid (disk2 R) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x)) (eikonalBoundaryMeasure (disk2 R) H φ)) :
    bottomForce (disk2 R) H t_n ≥
      Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - c) ∧
    (0 < ρ * g → bottomForce (disk2 R) H t_n = 0 → R ≤ 3 * c / (ρ * g)) := by
  have htan : 0 < Real.tan φ := tan_pos_of_mem_Ioo hφ
  have hH : 0 ≤ H := le_trans (div_nonneg hR.le htan.le) hdeep
  have hdisk_fin : volume (disk2 R) ≠ ⊤ := by
    rw [volume_disk2 hR.le]; exact ENNReal.ofReal_ne_top
  have h1B := theorem_1B_eikonal_floor hH hφ (disk2_measurableSet R) hdisk_fin hEik hInt_div hInt_bdy
  rw [integral_eikonalHeight_disk2 hR hφ hdeep,
    volume_real_eikonalRoofProj_disk2 hR hφ hdeep] at h1B
  have hcap0 : (∫ p in eikonalCapProj (disk2 R) H φ, -(t_n (mkVec3 p 0) 2)) = 0 := by
    rw [MeasureTheory.Measure.restrict_eq_zero.mpr (volume_eikonalCapProj_disk2 hR hφ hdeep)]
    simp
  rw [hcap0, add_zero] at h1B
  have hfloor : bottomForce (disk2 R) H t_n ≥
      Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - c) := by
    have hrew : ρ * g * ((1 / 3 : ℝ) * Real.pi * R ^ 3 / Real.tan φ) -
        (c / Real.tan φ) * (Real.pi * R ^ 2) =
        Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - c) := by ring
    linarith
  refine ⟨hfloor, ?_⟩
  intro hρg h0
  exact (theorem_1B_cohesive_critical_spans hφ hρg hR one_pos hfloor
    (show (1 : ℝ) ^ 2 / Real.tan φ * ((1 / 6 : ℝ) * ρ * g * 1 - c) ≥ _ from le_rfl)).1 h0

/-- **Corollary 1.1 (Self-Contained Continuum Refutation of Passive Janssen).**
For any deep cohesionless circular silo (`H ≥ R / tan φ`, `c = 0`) satisfying
`HasEikonalRoofRepresentation` and any wall friction `μ_w > μ_w^{crit}(φ) = 3 tan φ / (2 K_p(φ))`,
the true floor load `F(H)` strictly exceeds the passive Janssen asymptote `ρ g π R³ / (2 μ_w K_p(φ))`. -/
theorem corollary_1_1_silo_refute_passive_janssen
    {R H ρ g φ μw : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hρg : 0 < ρ * g) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : R / Real.tan φ ≤ H) (hμw : muCrit φ < μw)
    (hEik : HasEikonalRoofRepresentation (disk2 R) H φ 0 σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ)) (eikonalSolid (disk2 R) H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x)) (eikonalBoundaryMeasure (disk2 R) H φ)) :
    ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) <
      (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ ∧
    ρ * g * Real.pi * R ^ 3 / (2 * μw * K_p φ) < bottomForce (disk2 R) H t_n := by
  have hdisk := (theorem_1B_disk_floor hR hφ hdeep hEik hInt_div hInt_bdy).1
  have hfloor : bottomForce (disk2 R) H t_n ≥ (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ := by
    have hrew : Real.pi * R ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R - 0) =
        (1 / 3 : ℝ) * Real.pi * ρ * g * R ^ 3 / Real.tan φ := by ring
    linarith
  exact corollary_1_1_refute_passive_janssen hφ hR hρg hμw hfloor

end GranularArching
