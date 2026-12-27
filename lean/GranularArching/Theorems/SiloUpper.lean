-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.SiloFloor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Connected.Basic

/-!
# Theorem 2: Mobilized-Slip Janssen Envelope, Reverse-Janssen Ceiling, and Unconditional No Self-Locking

Proves all three parts of **Theorem 2** (`thm:mobilized_reverse`):
- **Theorem 2(2A)** (`theorem_2A_mobilized_envelope`, `theorem_2A_rough_envelope`): closure-free
  3D mobilized-slip exponentially saturating Janssen upper-bound envelope for arbitrary bounded
  Lipschitz cross-sections `D ⊂ ℝ²` and all `φ ∈ (0, π/2)`, `μ_w > 0`.
- **Theorem 2(2B) — Reverse-Janssen Ceiling** (`theorem_2B_reverse_janssen`):
  exponential upper bound under arbitrary wall shear direction (including downward-pushing walls
  `σ_nz < 0`).
- **Theorem 2(2B) — Unconditional Absence of Unloaded Self-Locking** (`theorem_2B_no_self_locking`):
  complete 6-step ball-virial unique-continuation proof showing that any cohesionless stress field
  in `C_MC(φ, 0)` on a connected open extended domain `Ω̃` with `div σ̃ = 0`, vanishing on a nonempty
  open subset (from a traction-free boundary patch), vanishes a.e. everywhere for ALL `φ ∈ (0, π/2)`
  and ALL boundary friction.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-! ## Theorem 2(2A): Closure-Free Mobilized-Slip Janssen Envelope -/

/-- **Theorem 2(2A) (Mobilized-Slip Janssen Upper-Bound Envelope, Arbitrary Bounded Lipschitz `D`).**
Under full downward wall slip `σ_nz = μ_w σ_nn` inside the 3D Coulomb wall cone
`√(σ_nz² + σ_nt²) ≤ μ_w σ_nn` with `σ_nn ≥ 0`, `h ≤ H_sup` (`H_sup > 0`), `λ_D^- = μ_w / H_sup`,
`η_D^- = λ_D^- R_max`, `β_- = 2 λ_D^- K_-(φ, η_D^-)`, and `M(0) = 0`, for EVERY `φ ∈ (0, π/2)`
and EVERY `μ_w > 0`, Eq. (eq:thm2A) holds:
`F(H) - λ_D^- M(H) ≤ Q_0 e^{-β_- H} + ρ g |D| (1 - e^{-β_- H}) / β_-`. -/
theorem theorem_2A_mobilized_envelope
    {D : Set Vec2} {μ_perim : Measure Vec2} {H ρ g φ μw Hsup Rmax : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3} {nWall : Vec2 → Vec2}
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμw : 0 < μw) (hHsup : 0 < Hsup) (hR : 0 ≤ Rmax)
    (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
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
      vec2NormSq n = 1 ∧ 0 ≤ σnn ∧
      Real.sqrt (σnz ^ 2 + σnt ^ 2) ≤ μw * σnn ∧
      σnz = μw * σnn ∧ h ≤ Hsup)
    (hM0 : topMoment D t_n = 0)
    (hInt1_div : IntegrableOn (fun x => dotProduct (Real.exp (2 * (μw / Hsup) * K_minus φ ((μw / Hsup) * Rmax) * x 2) • eZ) ((ρ * g) • eZ)) (siloDomain D H) volume)
    (hInt1_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => Real.exp (2 * (μw / Hsup) * K_minus φ ((μw / Hsup) * Rmax) * y 2) • eZ) x) (σ x)) (siloDomain D H) volume)
    (hInt1_bdy : Integrable (fun x => dotProduct (Real.exp (2 * (μw / Hsup) * K_minus φ ((μw / Hsup) * Rmax) * x 2) • eZ) (t_n x)) (siloBoundaryMeasure D μ_perim H))
    (hInt2_div : IntegrableOn (fun x => dotProduct (((μw / Hsup) * Real.exp (2 * (μw / Hsup) * K_minus φ ((μw / Hsup) * Rmax) * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) (siloDomain D H) volume)
    (hInt2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((μw / Hsup) * Real.exp (2 * (μw / Hsup) * K_minus φ ((μw / Hsup) * Rmax) * y 2)) • horizVec3 (horiz y)) x) (σ x)) (siloDomain D H) volume)
    (hInt2_bdy : Integrable (fun x => dotProduct (((μw / Hsup) * Real.exp (2 * (μw / Hsup) * K_minus φ ((μw / Hsup) * Rmax) * x 2)) • horizVec3 (horiz x)) (t_n x)) (siloBoundaryMeasure D μ_perim H)) :
    let lamD := μw / Hsup
    let β := 2 * lamD * K_minus φ (lamD * Rmax)
    bottomForce D H t_n - lamD * bottomMoment D H t_n ≤
      topSurcharge D t_n * Real.exp (-β * H) + ρ * g * volume.real D * expQuot β H := by
  intro lamD β
  have hlam_pos : 0 < lamD := div_pos hμw hHsup
  set K := K_minus φ (lamD * Rmax)
  have hK_pos : 0 < K := K_minus_pos hφ
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hGG1 := hGG Set.univ (fun y => Real.exp (β * y 2) • eZ) isOpen_univ (subset_univ _)
    (contDiffOn_exp_eZ β Set.univ) hInt1_div hInt1_grad hInt1_bdy
  have hGG2 := hGG Set.univ (fun y => (lamD * Real.exp (β * y 2)) • horizVec3 (horiz y))
    isOpen_univ (subset_univ _) (contDiffOn_exp_horiz lamD β Set.univ)
    hInt2_div hInt2_grad hInt2_bdy
  have hdiv1 : (∫ x in siloDomain D H, dotProduct (Real.exp (β * x 2) • eZ) ((ρ * g) • eZ)) =
      ρ * g * volume.real D * expQuotPos β H := by
    have hfn : (fun x : Vec3 => dotProduct (Real.exp (β * x 2) • eZ) ((ρ * g) • eZ)) =
        fun x => (ρ * g) * Real.exp (β * x 2) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, integral_const_mul, integral_siloDomain_exp hH.le hD_meas hD_fin β]; ring
  have hdiv2 : (∫ x in siloDomain D H,
      dotProduct ((lamD * Real.exp (β * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) = 0 := by
    have hfn : (fun x : Vec3 =>
        dotProduct ((lamD * Real.exp (β * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) =
        fun _ => 0 := by
      ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
    rw [hfn, integral_zero]
  rw [integral_siloBoundaryMeasure hInt1_bdy.aestronglyMeasurable hInt1_bdy] at hGG1
  rw [integral_siloBoundaryMeasure hInt2_bdy.aestronglyMeasurable hInt2_bdy] at hGG2
  have hb1_top : (∫ p in D, dotProduct (Real.exp (β * mkVec3 p 0 2) • eZ) (t_n (mkVec3 p 0))) =
      -topSurcharge D t_n := by
    unfold topSurcharge; rw [← integral_neg]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hb1_bot : (∫ p in D, dotProduct (Real.exp (β * mkVec3 p H 2) • eZ) (t_n (mkVec3 p H))) =
      Real.exp (β * H) * bottomForce D H t_n := by
    unfold bottomForce; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hb2_top : (∫ p in D, dotProduct ((lamD * Real.exp (β * mkVec3 p 0 2)) • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
      -lamD * topMoment D t_n := by
    unfold topMoment; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  have hb2_bot : (∫ p in D, dotProduct ((lamD * Real.exp (β * mkVec3 p H 2)) • horizVec3 (horiz (mkVec3 p H))) (t_n (mkVec3 p H))) =
      lamD * Real.exp (β * H) * bottomMoment D H t_n := by
    unfold bottomMoment; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  -- Wall integral inequality (reversed direction via Lemma 4(2)):
  -- ∫_{wall} lamD exp(β z) (h σ_nn + t σ_nt) ≤ ∫_{wall} exp(β z) σ_nz
  have hwall_ge :
      (∫ pz, dotProduct ((lamD * Real.exp (β * mkVec3 pz.1 pz.2 2)) • horizVec3 (horiz (mkVec3 pz.1 pz.2)))
        (t_n (mkVec3 pz.1 pz.2)) ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H)))) ≤
      ∫ pz, dotProduct (Real.exp (β * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2))
        ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
    have hI1w : Integrable (fun pz : Vec2 × ℝ =>
        dotProduct (Real.exp (β * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2)))
        (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
      have hw := hInt1_bdy.right_of_add_measure
      exact (integrable_map_measure hw.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hw
    have hI2w : Integrable (fun pz : Vec2 × ℝ =>
        dotProduct ((lamD * Real.exp (β * mkVec3 pz.1 pz.2 2)) • horizVec3 (horiz (mkVec3 pz.1 pz.2)))
          (t_n (mkVec3 pz.1 pz.2)))
        (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
      have hw := hInt2_bdy.right_of_add_measure
      exact (integrable_map_measure hw.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hw
    refine integral_mono_ae hI2w hI1w ?_
    filter_upwards [hWall] with pz hW
    rcases hW with ⟨hn1, hσnn, hcone, hmob, hh_le⟩
    set p := pz.1
    set n := nWall p
    set t := horizTangent n
    set tr := t_n (mkVec3 p pz.2)
    have hrhs : dotProduct (Real.exp (β * mkVec3 p pz.2 2) • eZ) tr = Real.exp (β * pz.2) * tr 2 := by
      simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
    have hdecomp : dotProduct p (horiz tr) =
        dotProduct p n * dotProduct n (horiz tr) + dotProduct p t * dotProduct t (horiz tr) := by
      have hn1' : n 0 ^ 2 + n 1 ^ 2 = 1 := by
        simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using hn1
      simp only [t, dotProduct, horizTangent, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -(p 0 * horiz tr 0 + p 1 * horiz tr 1) * hn1'
    have hlhs : dotProduct ((lamD * Real.exp (β * mkVec3 p pz.2 2)) • horizVec3 (horiz (mkVec3 p pz.2))) tr =
        Real.exp (β * pz.2) * (lamD * (dotProduct p n * dotProduct n (horiz tr) +
          dotProduct p t * dotProduct t (horiz tr))) := by
      rw [← hdecomp]
      simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
    rw [hlhs, hrhs]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hL4 := (lemma_4_wall_cone_mobilized (t := dotProduct p t) hμw.le hσnn hcone hmob hh_le).2.2
    dsimp [lamD]
    rw [div_mul_eq_mul_div, div_le_iff₀ hHsup]
    linarith
  -- Volume integral inequality via Lemma 3(2): ∫_Ω grad v₁ : σ ≤ ∫_Ω grad v₂ : σ
  have hvol_ge :
      (∫ x in siloDomain D H,
        frobInner (gradVec (fun y => Real.exp (β * y 2) • eZ) x) (σ x)) ≤
      ∫ x in siloDomain D H,
        frobInner (gradVec (fun y => (lamD * Real.exp (β * y 2)) • horizVec3 (horiz y)) x) (σ x) := by
    refine setIntegral_mono_ae_restrict hInt1_grad hInt2_grad ?_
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
    have hA := (lemma_3_lower hφ (mul_nonneg hlam_pos.le hR) hK_pos).mpr le_rfl
    have hp_bd : |β / 2| * vec2Norm (horiz x) ≤ (lamD * Rmax) * K := by
      rw [abs_of_nonneg (by linarith)]
      have h1 : β / 2 = lamD * K := by dsimp [β]; ring
      rw [h1]
      have h2 := hdom (horiz x) hpx
      calc lamD * K * vec2Norm (horiz x)
          ≤ lamD * K * Rmax := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = lamD * Rmax * K := by ring
    have hpt := horiz_virial_ge_zero hφ hA hσx hp_bd
    have hrewrite :
        lamD * Real.exp (β * x 2) *
          (σ x 0 0 + σ x 1 1 + β * dotProduct (horiz x) (horizShear (σ x))) -
        β * Real.exp (β * x 2) * σ x 2 2 =
        lamD * Real.exp (β * x 2) *
          (σ x 0 0 + σ x 1 1 + 2 * (β / 2) * dotProduct (horiz x) (horizShear (σ x)) -
            2 * K * σ x 2 2) := by
      dsimp [β]; ring
    have hnn : 0 ≤ lamD * Real.exp (β * x 2) *
        (σ x 0 0 + σ x 1 1 + 2 * (β / 2) * dotProduct (horiz x) (horizShear (σ x)) -
          2 * K * σ x 2 2) :=
      mul_nonneg (by positivity) hpt
    linarith
  rw [hdiv1, hb1_top, hb1_bot] at hGG1
  rw [hdiv2, hb2_top, hb2_bot, hM0, mul_zero, zero_add] at hGG2
  have hcombined :
      Real.exp (β * H) * (bottomForce D H t_n - lamD * bottomMoment D H t_n) ≤
        topSurcharge D t_n + ρ * g * volume.real D * expQuotPos β H := by
    linarith
  have hexp_pos : 0 < Real.exp (-β * H) := Real.exp_pos _
  have hmul_exp := mul_le_mul_of_nonneg_right hcombined hexp_pos.le
  have hcancel : Real.exp (β * H) * (bottomForce D H t_n - lamD * bottomMoment D H t_n) *
      Real.exp (-β * H) = bottomForce D H t_n - lamD * bottomMoment D H t_n := by
    rw [mul_right_comm, ← Real.exp_add, show β * H + -β * H = 0 by ring, Real.exp_zero, one_mul]
  have hquot : expQuotPos β H * Real.exp (-β * H) = expQuot β H := by
    unfold expQuotPos expQuot
    rw [ite_eq_right_iff.mpr (fun h => (hβ_pos.ne' h).elim),
      ite_eq_right_iff.mpr (fun h => (hβ_pos.ne' h).elim),
      div_mul_eq_mul_div, sub_mul, ← Real.exp_add,
      show β * H + -β * H = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel, add_mul, mul_assoc (ρ * g * volume.real D), hquot] at hmul_exp
  exact hmul_exp

/-- **Theorem 2(2A) Frictional Floor Ceiling (Eq. `eq:thm2A_rough`).** -/
theorem theorem_2A_rough_envelope
    {F M Q0 ρ g volD β H lamD Rmax μb : ℝ}
    (hlam : 0 ≤ lamD) (hsub : lamD * Rmax * μb < 1)
    (h2A : F - lamD * M ≤ Q0 * Real.exp (-β * H) + ρ * g * volD * expQuot β H)
    (hM : |M| ≤ μb * Rmax * F) :
    F ≤ (1 / (1 - lamD * Rmax * μb)) *
      (Q0 * Real.exp (-β * H) + ρ * g * volD * expQuot β H) := by
  have hden : 0 < 1 - lamD * Rmax * μb := by linarith
  have hge : (1 - lamD * Rmax * μb) * F ≤ F - lamD * M := by
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : lamD * M ≤ lamD * (μb * Rmax * F) := mul_le_mul_of_nonneg_left (le_trans h1 hM) hlam
    linarith
  rw [one_div_mul_eq_div, le_div_iff₀ hden]
  linarith

/-! ## Theorem 2(2B): Reverse-Janssen Ceiling -/

/-- **Theorem 2(2B) (Reverse-Janssen Exponential Ceiling, Eq. `eq:thm2B`).**
Under arbitrary wall shear direction inside the 3D Coulomb wall cone `√(σ_nz² + σ_nt²) ≤ μ_w σ_nn`,
on a star-shaped cross-section with `η_D^+ = λ_D^+ R_max < cot φ` and `M(0) = 0`, setting
`α_+ = 2 λ_D^+ K_+(φ, η_D^+)`, every admissible stress field satisfies:
`F(H) + λ_D^+ M(H) ≤ Q_0 e^{+α_+ H} + ρ g |D| (e^{+α_+ H} - 1) / α_+`. -/
theorem theorem_2B_reverse_janssen
    {D : Set Vec2} {μ_perim : Measure Vec2} {H ρ g φ μw lamD Rmax : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3} {nWall : Vec2 → Vec2}
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμw : 0 ≤ μw) (hlam_nn : 0 ≤ lamD) (hR : 0 ≤ Rmax)
    (hη : lamD * Rmax < 1 / Real.tan φ)
    (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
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
    (hInt1_div : IntegrableOn (fun x => dotProduct (Real.exp (-(2 * lamD * K_plus φ (lamD * Rmax)) * x 2) • eZ) ((ρ * g) • eZ)) (siloDomain D H) volume)
    (hInt1_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => Real.exp (-(2 * lamD * K_plus φ (lamD * Rmax)) * y 2) • eZ) x) (σ x)) (siloDomain D H) volume)
    (hInt1_bdy : Integrable (fun x => dotProduct (Real.exp (-(2 * lamD * K_plus φ (lamD * Rmax)) * x 2) • eZ) (t_n x)) (siloBoundaryMeasure D μ_perim H))
    (hInt2_div : IntegrableOn (fun x => dotProduct ((lamD * Real.exp (-(2 * lamD * K_plus φ (lamD * Rmax)) * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) (siloDomain D H) volume)
    (hInt2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => (lamD * Real.exp (-(2 * lamD * K_plus φ (lamD * Rmax)) * y 2)) • horizVec3 (horiz y)) x) (σ x)) (siloDomain D H) volume)
    (hInt2_bdy : Integrable (fun x => dotProduct ((lamD * Real.exp (-(2 * lamD * K_plus φ (lamD * Rmax)) * x 2)) • horizVec3 (horiz x)) (t_n x)) (siloBoundaryMeasure D μ_perim H)) :
    let α := 2 * lamD * K_plus φ (lamD * Rmax)
    bottomForce D H t_n + lamD * bottomMoment D H t_n ≤
      topSurcharge D t_n * Real.exp (α * H) + ρ * g * volume.real D * expQuotPos α H := by
  intro α
  set K := K_plus φ (lamD * Rmax)
  have hK_pos : 0 < K := K_plus_pos hφ (mul_nonneg hlam_nn hR) hη
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hGG1 := hGG Set.univ (fun y => Real.exp (-α * y 2) • eZ) isOpen_univ (subset_univ _)
    (contDiffOn_exp_eZ (-α) Set.univ) hInt1_div hInt1_grad hInt1_bdy
  have hGG2 := hGG Set.univ (fun y => (lamD * Real.exp (-α * y 2)) • horizVec3 (horiz y))
    isOpen_univ (subset_univ _) (contDiffOn_exp_horiz lamD (-α) Set.univ)
    hInt2_div hInt2_grad hInt2_bdy
  have hdiv1 : (∫ x in siloDomain D H, dotProduct (Real.exp (-α * x 2) • eZ) ((ρ * g) • eZ)) =
      ρ * g * volume.real D * expQuot α H := by
    have hfn : (fun x : Vec3 => dotProduct (Real.exp (-α * x 2) • eZ) ((ρ * g) • eZ)) =
        fun x => (ρ * g) * Real.exp (-α * x 2) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, integral_const_mul, integral_siloDomain_exp_neg hH.le hD_meas hD_fin α]; ring
  have hdiv2 : (∫ x in siloDomain D H,
      dotProduct ((lamD * Real.exp (-α * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) = 0 := by
    have hfn : (fun x : Vec3 =>
        dotProduct ((lamD * Real.exp (-α * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) =
        fun _ => 0 := by
      ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
    rw [hfn, integral_zero]
  rw [integral_siloBoundaryMeasure hInt1_bdy.aestronglyMeasurable hInt1_bdy] at hGG1
  rw [integral_siloBoundaryMeasure hInt2_bdy.aestronglyMeasurable hInt2_bdy] at hGG2
  have hb1_top : (∫ p in D, dotProduct (Real.exp (-α * mkVec3 p 0 2) • eZ) (t_n (mkVec3 p 0))) =
      -topSurcharge D t_n := by
    unfold topSurcharge; rw [← integral_neg]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hb1_bot : (∫ p in D, dotProduct (Real.exp (-α * mkVec3 p H 2) • eZ) (t_n (mkVec3 p H))) =
      Real.exp (-α * H) * bottomForce D H t_n := by
    unfold bottomForce; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hb2_top : (∫ p in D, dotProduct ((lamD * Real.exp (-α * mkVec3 p 0 2)) • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
      -lamD * topMoment D t_n := by
    unfold topMoment; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  have hb2_bot : (∫ p in D, dotProduct ((lamD * Real.exp (-α * mkVec3 p H 2)) • horizVec3 (horiz (mkVec3 p H))) (t_n (mkVec3 p H))) =
      lamD * Real.exp (-α * H) * bottomMoment D H t_n := by
    unfold bottomMoment; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_meas fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  -- Wall integral: 0 ≤ ∫_{wall} exp(-α z) (σ_nz + lamD (h σ_nn + t σ_nt))
  have hwall_nn :
      0 ≤ (∫ pz, dotProduct (Real.exp (-α * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2))
            ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H)))) +
          (∫ pz, dotProduct ((lamD * Real.exp (-α * mkVec3 pz.1 pz.2 2)) • horizVec3 (horiz (mkVec3 pz.1 pz.2)))
            (t_n (mkVec3 pz.1 pz.2)) ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H)))) := by
    have hI1w : Integrable (fun pz : Vec2 × ℝ =>
        dotProduct (Real.exp (-α * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2)))
        (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
      have hw := hInt1_bdy.right_of_add_measure
      exact (integrable_map_measure hw.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hw
    have hI2w : Integrable (fun pz : Vec2 × ℝ =>
        dotProduct ((lamD * Real.exp (-α * mkVec3 pz.1 pz.2 2)) • horizVec3 (horiz (mkVec3 pz.1 pz.2)))
          (t_n (mkVec3 pz.1 pz.2)))
        (μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
      have hw := hInt2_bdy.right_of_add_measure
      exact (integrable_map_measure hw.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hw
    rw [← integral_add hI1w hI2w]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hWall] with pz hW
    rcases hW with ⟨hn1, hσnn, hcone, hcorn, hlam_bd⟩
    set p := pz.1
    set n := nWall p
    set t := horizTangent n
    set tr := t_n (mkVec3 p pz.2)
    have hdecomp : dotProduct p (horiz tr) =
        dotProduct p n * dotProduct n (horiz tr) + dotProduct p t * dotProduct t (horiz tr) := by
      have hn1' : n 0 ^ 2 + n 1 ^ 2 = 1 := by
        simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using hn1
      simp only [t, dotProduct, horizTangent, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -(p 0 * horiz tr 0 + p 1 * horiz tr 1) * hn1'
    have hsum_eq :
        dotProduct (Real.exp (-α * mkVec3 p pz.2 2) • eZ) tr +
        dotProduct ((lamD * Real.exp (-α * mkVec3 p pz.2 2)) • horizVec3 (horiz (mkVec3 p pz.2))) tr =
        Real.exp (-α * pz.2) * (tr 2 + lamD * (dotProduct p n * dotProduct n (horiz tr) +
          dotProduct p t * dotProduct t (horiz tr))) := by
      rw [← hdecomp]
      simp [mkVec3, eZ, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
    rw [hsum_eq]
    apply mul_nonneg (Real.exp_pos _).le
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
    have hneg : -(tr 2) ≤ lamD * (dotProduct p n * dotProduct n (horiz tr) +
        dotProduct p t * dotProduct t (horiz tr)) :=
      calc -(tr 2) ≤ |tr 2| := neg_le_abs _
        _ ≤ (μw / Real.sqrt (dotProduct p n ^ 2 - μw ^ 2 * dotProduct p t ^ 2)) *
              (dotProduct p n * dotProduct n (horiz tr) + dotProduct p t * dotProduct t (horiz tr)) := hL4
        _ ≤ lamD * (dotProduct p n * dotProduct n (horiz tr) +
              dotProduct p t * dotProduct t (horiz tr)) :=
            mul_le_mul_of_nonneg_right hlam_bd hnn_rhs
    linarith
  -- Volume integral: ∫_Ω (grad v₁ : σ + grad v₂ : σ) ≤ 0
  have hvol_le :
      (∫ x in siloDomain D H,
        frobInner (gradVec (fun y => Real.exp (-α * y 2) • eZ) x) (σ x)) +
      (∫ x in siloDomain D H,
        frobInner (gradVec (fun y => (lamD * Real.exp (-α * y 2)) • horizVec3 (horiz y)) x) (σ x)) ≤ 0 := by
    rw [← integral_add hInt1_grad hInt2_grad]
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
    refine integral_nonpos_of_ae ?_
    filter_upwards [hMC, hdom_silo] with x hσx hpx
    rw [frobInner_gradVec_exp_eZ, frobInner_gradVec_exp_horiz]
    by_cases hlam0 : lamD = 0
    · simp [hlam0]
    · have hA := (lemma_3_upper hφ (mul_nonneg hlam_nn hR) hK_pos).mpr ⟨hη, le_rfl⟩
      have hp_bd : |-(α / 2)| * vec2Norm (horiz x) ≤ (lamD * Rmax) * K := by
        rw [abs_neg, abs_of_nonneg (by linarith)]
        have h1 : α / 2 = lamD * K := by dsimp [α]; ring
        rw [h1]
        calc lamD * K * vec2Norm (horiz x)
            ≤ lamD * K * Rmax := mul_le_mul_of_nonneg_left (hdom (horiz x) hpx) (by positivity)
          _ = lamD * Rmax * K := by ring
      have hpt := horiz_virial_le_zero hφ hA hσx hp_bd
      have hrewrite :
          -α * Real.exp (-α * x 2) * σ x 2 2 +
          lamD * Real.exp (-α * x 2) *
            (σ x 0 0 + σ x 1 1 + -α * dotProduct (horiz x) (horizShear (σ x))) =
          lamD * Real.exp (-α * x 2) *
            (σ x 0 0 + σ x 1 1 + 2 * (-(α / 2)) * dotProduct (horiz x) (horizShear (σ x)) -
              2 * K * σ x 2 2) := by
        dsimp [α]; ring
      rw [hrewrite]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpt
  rw [hdiv1, hb1_top, hb1_bot] at hGG1
  rw [hdiv2, hb2_top, hb2_bot, hM0, mul_zero, zero_add] at hGG2
  have hcombined :
      Real.exp (-α * H) * (bottomForce D H t_n + lamD * bottomMoment D H t_n) ≤
        topSurcharge D t_n + ρ * g * volume.real D * expQuot α H := by
    linarith
  have hexp_pos : 0 < Real.exp (α * H) := Real.exp_pos _
  have hmul_exp := mul_le_mul_of_nonneg_right hcombined hexp_pos.le
  have hcancel : Real.exp (-α * H) * (bottomForce D H t_n + lamD * bottomMoment D H t_n) *
      Real.exp (α * H) = bottomForce D H t_n + lamD * bottomMoment D H t_n := by
    rw [mul_right_comm, ← Real.exp_add, show -α * H + α * H = 0 by ring, Real.exp_zero, one_mul]
  have hquot : expQuot α H * Real.exp (α * H) = expQuotPos α H := by
    unfold expQuot expQuotPos
    by_cases hα0 : α = 0
    · simp [hα0]
    · rw [ite_eq_right_iff.mpr (fun h => (hα0 h).elim),
        ite_eq_right_iff.mpr (fun h => (hα0 h).elim),
        div_mul_eq_mul_div, sub_mul, ← Real.exp_add,
        show -α * H + α * H = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel, add_mul, mul_assoc (ρ * g * volume.real D), hquot] at hmul_exp
  exact hmul_exp

/-! ## Theorem 2(2B) / Corollary 2B.1: Unconditional 3D Ball-Virial No-Self-Locking Theorem -/

lemma isOpen_openBall3 (x₀ : Vec3) (R : ℝ) : IsOpen (openBall3 x₀ R) := by
  have hcont : Continuous (fun x : Vec3 => vec3NormSq (x - x₀)) := by
    have hfn : (fun x : Vec3 => vec3NormSq (x - x₀)) =
        fun x => (x 0 - x₀ 0) * (x 0 - x₀ 0) + (x 1 - x₀ 1) * (x 1 - x₀ 1) +
          (x 2 - x₀ 2) * (x 2 - x₀ 2) := by
      ext x; simp [vec3NormSq, dotProduct, Fin.sum_univ_three]
    rw [hfn]
    fun_prop
  exact isOpen_lt hcont continuous_const

lemma openBall3_subset_closedBall3 {x₀ : Vec3} {R : ℝ} :
    openBall3 x₀ R ⊆ closedBall3 x₀ R := fun _ hx => show vec3NormSq _ ≤ _ from le_of_lt hx

private lemma vec3Norm_triangle (a b : Vec3) : vec3Norm (a + b) ≤ vec3Norm a + vec3Norm b := by
  have hsq : vec3NormSq (a + b) ≤ (vec3Norm a + vec3Norm b) ^ 2 := by
    have hexp : vec3NormSq (a + b) = vec3NormSq a + 2 * dotProduct a b + vec3NormSq b := by
      unfold vec3NormSq; simp only [add_dotProduct, dotProduct_add]; rw [dotProduct_comm b a]; ring
    rw [hexp, add_sq, vec3Norm_sq, vec3Norm_sq]
    have hcs : (dotProduct a b) ^ 2 ≤ vec3NormSq a * vec3NormSq b := by
      simp only [dotProduct, vec3NormSq, Fin.sum_univ_three]
      nlinarith only [sq_nonneg (a 0 * b 1 - a 1 * b 0),
        sq_nonneg (a 0 * b 2 - a 2 * b 0),
        sq_nonneg (a 1 * b 2 - a 2 * b 1)]
    have hcs2 : dotProduct a b ≤ vec3Norm a * vec3Norm b := by
      have h1 : (vec3Norm a * vec3Norm b) ^ 2 = vec3NormSq a * vec3NormSq b := by
        rw [mul_pow, vec3Norm_sq, vec3Norm_sq]
      have hnn : 0 ≤ vec3Norm a * vec3Norm b := mul_nonneg (vec3Norm_nonneg a) (vec3Norm_nonneg b)
      nlinarith only [hcs, h1, hnn]
    linarith
  have h1 : vec3Norm (a + b) ^ 2 ≤ (vec3Norm a + vec3Norm b) ^ 2 := by rwa [vec3Norm_sq]
  nlinarith only [h1, vec3Norm_nonneg (a + b), vec3Norm_nonneg a, vec3Norm_nonneg b]

/-- Single-ball virial propagation (Steps 3–5 of Corollary 2B.1):
if `σ̃ ∈ C_MC(φ, 0)` a.e. on `Ω̃`, `σ̃ = 0` a.e. on `B_{r₀}(x₀)`, `closedBall3 x₀ R ⊆ Ω̃`,
and `σ̃` has cone-preserving mollification `[OT-5]`, then `σ̃ = 0` a.e. on `B_R(x₀)`. -/
theorem ball_virial_zero_propagation
    {Ωtilde : Set Vec3} {φ : ℝ} {σtilde : Vec3 → Mat3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ωtilde, InMohrCoulombZero φ (σtilde x))
    (hMoll : HasConePreservingMollification Ωtilde φ σtilde)
    {x₀ : Vec3} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hlt : r₀ < R)
    (hsub : closedBall3 x₀ R ⊆ Ωtilde)
    (hIntR : IntegrableOn (fun x => (σtilde x).trace) (openBall3 x₀ R) volume)
    (hzero : ∀ᵐ x ∂volume.restrict (openBall3 x₀ r₀), σtilde x = 0) :
    ∀ᵐ x ∂volume.restrict (openBall3 x₀ R), σtilde x = 0 := by
  obtain ⟨σSeq, μSph, hSeqMC, hSeqZero, hSeqGG, hSeqDeriv, hSeqInt, hSeqLim⟩ :=
    hMoll x₀ r₀ R hr₀ hlt hsub hzero
  set p : ℝ := 2 * K_p φ + 1
  have hp_pos : 0 < p := by dsimp [p]; linarith [K_p_pos hφ]
  -- For every mollifier index k, G_k(R) = 0
  have hGk_zero : ∀ k : ℕ, ∫ x in openBall3 x₀ R, (σSeq k x).trace = 0 := by
    intro k
    set G : ℝ → ℝ := fun r => ∫ x in openBall3 x₀ r, (σSeq k x).trace
    -- Step 3 & 4: for every r ∈ (0, R], G'(r) ≤ (p / r) * G(r)
    have hODE : ∀ r : ℝ, 0 < r → r ≤ R →
        (∫ x, (σSeq k x).trace ∂(μSph r)) ≤ (p / r) * G r := by
      intro r hr hrR
      have hGG := hSeqGG k r hr hrR Set.univ (fun y => y - x₀) isOpen_univ (subset_univ _)
        (contDiffOn_sub_const x₀ Set.univ)
        (by simp [dotProduct])
        (by
          have hfn : (fun x => frobInner (gradVec (fun y => y - x₀) x) (σSeq k x)) =
              fun x => (σSeq k x).trace := by
            ext x; rw [gradVec_sub_const, frobInner_one_left]
          rw [hfn]; exact (hSeqInt k r hr hrR).1)
        (hSeqInt k r hr hrR).2.2.1
      have hdiv0 : (∫ x in openBall3 x₀ r, dotProduct (x - x₀) (0 : Vec3)) = 0 := by
        simp [dotProduct]
      have hgrad : (∫ x in openBall3 x₀ r, frobInner (gradVec (fun y => y - x₀) x) (σSeq k x)) = G r := by
        have hfn : (fun x => frobInner (gradVec (fun y => y - x₀) x) (σSeq k x)) =
            fun x => (σSeq k x).trace := by
          ext x; rw [gradVec_sub_const, frobInner_one_left]
        rw [hfn]
      rw [hdiv0, zero_add, hgrad] at hGG
      -- Pointwise cone trace bound on ∂B_r(x₀)
      have hbd_ae : ∀ᵐ x ∂(μSph r),
          (σSeq k x).trace ≤ (p / r) * dotProduct (x - x₀) ((σSeq k x).mulVec ((1 / r) • (x - x₀))) := by
        filter_upwards [(hSeqInt k r hr hrR).2.2.2] with x hunit
        have hx_in : x ∈ closedBall3 x₀ R := by
          change vec3NormSq (x - x₀) ≤ R ^ 2
          have hnorm : vec3NormSq ((1 / r) • (x - x₀)) = (1 / r) ^ 2 * vec3NormSq (x - x₀) := by
            unfold vec3NormSq
            rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
          rw [hnorm] at hunit
          have hsq : vec3NormSq (x - x₀) = r ^ 2 := by
            rw [one_div_pow, one_div, inv_mul_eq_div, div_eq_iff (pow_ne_zero 2 hr.ne')] at hunit
            linarith
          rw [hsq]; exact pow_le_pow_left₀ hr.le hrR 2
        have htr := mc_trace_le_mul_normalStress hφ (hSeqMC k x hx_in) hunit
        have hdot_eq : dotProduct (x - x₀) ((σSeq k x).mulVec ((1 / r) • (x - x₀))) =
            r * normalStress (σSeq k x) ((1 / r) • (x - x₀)) := by
          unfold normalStress
          have hx_eq : x - x₀ = r • ((1 / r) • (x - x₀)) := by
            rw [smul_smul, mul_one_div_cancel hr.ne', one_smul]
          conv_lhs => arg 1; rw [hx_eq]
          rw [smul_dotProduct, smul_eq_mul]
        rw [hdot_eq]
        have hcancel : (p / r) * (r * normalStress (σSeq k x) ((1 / r) • (x - x₀))) =
            p * normalStress (σSeq k x) ((1 / r) • (x - x₀)) := by
          field_simp [hr.ne']
        rw [hcancel]; exact htr
      calc ∫ x, (σSeq k x).trace ∂(μSph r)
          ≤ ∫ x, (p / r) * dotProduct (x - x₀) ((σSeq k x).mulVec ((1 / r) • (x - x₀))) ∂(μSph r) :=
            integral_mono_ae (hSeqInt k r hr hrR).2.1
              ((hSeqInt k r hr hrR).2.2.1.const_mul (p / r)) hbd_ae
        _ = (p / r) * ∫ x, dotProduct (x - x₀) ((σSeq k x).mulVec ((1 / r) • (x - x₀))) ∂(μSph r) :=
            integral_const_mul _ _
        _ = (p / r) * G r := by rw [← hGG]
    -- Step 5: r ↦ r^(-p) * G(r) is antitone on [r₀/2, R]
    set Hfn : ℝ → ℝ := fun r => r ^ (-p) * G r
    have hDerivH : ∀ r ∈ Icc (r₀ / 2) R,
        HasDerivAt Hfn (r ^ (-p) * ((∫ x, (σSeq k x).trace ∂(μSph r)) - (p / r) * G r)) r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr.1
      have hG' := hSeqDeriv k r hr_pos hr.2
      have hpow' : HasDerivAt (fun s : ℝ => s ^ (-p)) ((-p) * r ^ (-p - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
      have hmul := hpow'.mul hG'
      convert hmul using 1
      have hrp : r ^ (-p - 1) = r ^ (-p) / r := by
        rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg_one, div_eq_mul_inv]
      rw [hrp]; ring
    have hContH : ContinuousOn Hfn (Icc (r₀ / 2) R) :=
      fun r hr => (hDerivH r hr).continuousAt.continuousWithinAt
    have hDiffH : DifferentiableOn ℝ Hfn (interior (Icc (r₀ / 2) R)) :=
      fun r hr => (hDerivH r (interior_subset hr)).differentiableAt.differentiableWithinAt
    have hAntiH : AntitoneOn Hfn (Icc (r₀ / 2) R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hContH hDiffH ?_
      intro r hr
      have hr_mem : r ∈ Icc (r₀ / 2) R := interior_subset hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr_mem.1
      rw [(hDerivH r hr_mem).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hr_pos _).le
        (sub_nonpos.mpr (hODE r hr_pos hr_mem.2))
    have hG_r0 : G (r₀ / 2) = 0 := by
      dsimp [G]
      have h0 : ∀ x ∈ openBall3 x₀ (r₀ / 2), (σSeq k x).trace = 0 := fun x hx => by
        rw [hSeqZero k x hx, Matrix.trace_zero]
      have hae : ∀ᵐ x ∂volume.restrict (openBall3 x₀ (r₀ / 2)), (σSeq k x).trace = 0 := by
        filter_upwards [ae_restrict_mem (isOpen_openBall3 x₀ (r₀ / 2)).measurableSet] with x hx
        exact h0 x hx
      rw [integral_congr_ae hae, integral_zero]
    have hHR_le : Hfn R ≤ 0 := by
      have h1 : Hfn R ≤ Hfn (r₀ / 2) :=
        hAntiH ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have h2 : Hfn (r₀ / 2) = 0 := by dsimp [Hfn]; rw [hG_r0, mul_zero]
      linarith
    have hGR_nn : 0 ≤ G R := by
      dsimp [G]
      refine setIntegral_nonneg (isOpen_openBall3 x₀ R).measurableSet fun x hx => ?_
      exact mc_trace_nonneg (hSeqMC k x (openBall3_subset_closedBall3 hx))
    have hR_pos : 0 < R := lt_trans hr₀ hlt
    have hRp_pos : 0 < R ^ (-p) := Real.rpow_pos_of_pos hR_pos (-p)
    have hGR_le : G R ≤ 0 := by
      dsimp [Hfn] at hHR_le
      nlinarith
    exact le_antisymm hGR_le hGR_nn
  -- Pass to the limit k → ∞: ∫_{B_R(x₀)} Tr(σ̃) = 0
  have hint_zero : ∫ x in openBall3 x₀ R, (σtilde x).trace = 0 := by
    have hlim0 : Tendsto (fun k => ∫ x in openBall3 x₀ R, (σSeq k x).trace) atTop (𝓝 0) := by
      simp only [hGk_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hSeqLim hlim0
  have hsub_open : openBall3 x₀ R ⊆ Ωtilde := openBall3_subset_closedBall3.trans hsub
  have hMC_R : ∀ᵐ x ∂volume.restrict (openBall3 x₀ R), InMohrCoulombZero φ (σtilde x) :=
    ae_restrict_of_ae_restrict_of_subset hsub_open hMC
  have htr_nn : 0 ≤ᵐ[volume.restrict (openBall3 x₀ R)] fun x => (σtilde x).trace := by
    filter_upwards [hMC_R] with x hx
    exact mc_trace_nonneg hx
  have htr_zero : (fun x => (σtilde x).trace) =ᵐ[volume.restrict (openBall3 x₀ R)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae htr_nn hIntR).mp hint_zero
  filter_upwards [hMC_R, htr_zero] with x hmc htr
  exact mc_eq_zero_of_trace_eq_zero hmc htr

lemma closedBall3_subset_of_isOpen {Ω : Set Vec3} (hΩ : IsOpen Ω) {y : Vec3} (hy : y ∈ Ω) :
    ∃ R : ℝ, 0 < R ∧ closedBall3 y R ⊆ Ω := by
  rw [Metric.isOpen_iff] at hΩ
  obtain ⟨ε, hε, hball⟩ := hΩ y hy
  refine ⟨ε / 2, by linarith, fun x hx => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  have hsq : (x i - y i) ^ 2 ≤ vec3NormSq (x - y) := by
    simp only [vec3NormSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply, sq]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith only [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hbd : (x i - y i) ^ 2 ≤ (ε / 2) ^ 2 := le_trans hsq hx
  rw [abs_lt]; constructor <;> nlinarith only [hbd, hε]

/-- **Theorem 2(2B) — Unconditional Absence of Unloaded Self-Locking (Corollary 2B.1).**
For ANY connected open extended domain `Ω̃ ⊂ ℝ³` (formed by adjoining a small ball across a
nonempty relatively open traction-free patch `Γ₀ ⊂ ∂Ω`), ANY friction angle `φ ∈ (0, π/2)`,
and ANY `σ̃ ∈ C_MC(φ, 0)` a.e. in `Ω̃` obeying cone-preserving mollification `[OT-5]` and
vanishing a.e. on a nonempty open ball `B_{ρ₀}(p₀) ⊂ Ω̃`, necessarily `σ̃ = 0` a.e. in `Ω̃`
(and hence on `Ω ⊆ Ω̃`)! -/
theorem theorem_2B_no_self_locking
    {Ωtilde : Set Vec3} {φ : ℝ} {σtilde : Vec3 → Mat3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hOpen : IsOpen Ωtilde) (hConn : IsPreconnected Ωtilde)
    (hMC : ∀ᵐ x ∂volume.restrict Ωtilde, InMohrCoulombZero φ (σtilde x))
    (hLocInt : ∀ x₀ R, 0 < R → closedBall3 x₀ R ⊆ Ωtilde →
      IntegrableOn (fun x => (σtilde x).trace) (openBall3 x₀ R) volume)
    (hMoll : HasConePreservingMollification Ωtilde φ σtilde)
    {p₀ : Vec3} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hp₀_ball : openBall3 p₀ ρ₀ ⊆ Ωtilde)
    (hZeroPatch : ∀ᵐ x ∂volume.restrict (openBall3 p₀ ρ₀), σtilde x = 0) :
    ∀ᵐ x ∂volume.restrict Ωtilde, σtilde x = 0 := by
  -- Step 6: Clopen connectivity propagation on Ωtilde
  set S : Set Vec3 := {x ∈ Ωtilde | ∃ ρ > 0, openBall3 x ρ ⊆ Ωtilde ∧
    ∀ᵐ y ∂volume.restrict (openBall3 x ρ), σtilde y = 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨_, ρ, hρ, hsub, hzero⟩
    refine ⟨openBall3 x ρ, ?_, isOpen_openBall3 x ρ, ?_⟩
    · intro y hy
      refine ⟨hsub hy, ?_⟩
      -- Pick a smaller openBall3 y δ ⊆ openBall3 x ρ
      obtain ⟨δ, hδ, hδ_sub⟩ := closedBall3_subset_of_isOpen (isOpen_openBall3 x ρ) hy
      have hopen_sub : openBall3 y δ ⊆ openBall3 x ρ := openBall3_subset_closedBall3.trans hδ_sub
      exact ⟨δ, hδ, hopen_sub.trans hsub, ae_restrict_of_ae_restrict_of_subset hopen_sub hzero⟩
    · simp [openBall3, vec3NormSq, dotProduct]; positivity
  have hS_nonempty : (Ωtilde ∩ S).Nonempty := by
    refine ⟨p₀, hp₀_ball (by simp [openBall3, vec3NormSq, dotProduct]; positivity),
      hp₀_ball (by simp [openBall3, vec3NormSq, dotProduct]; positivity), ρ₀, hρ₀, hp₀_ball, hZeroPatch⟩
  -- Complement Ωtilde \ S is also open (so S is closed in Ωtilde)
  have hCompl_open : IsOpen (Ωtilde \ S) := by
    rw [isOpen_iff_forall_mem_open]
    intro y ⟨hyΩ, hyNotS⟩
    obtain ⟨R2, hR2_pos, hR2_sub⟩ := closedBall3_subset_of_isOpen hOpen hyΩ
    set R := R2 / 2
    have hR_pos : 0 < R := by dsimp [R]; linarith
    refine ⟨openBall3 y (R / 2), ?_, isOpen_openBall3 y (R / 2),
      by simp [openBall3, vec3NormSq, dotProduct]; positivity⟩
    intro x₀ hx₀
    have hx₀_in_Ω : x₀ ∈ Ωtilde := by
      apply hR2_sub
      change vec3NormSq (x₀ - y) ≤ R2 ^ 2
      have h1 : vec3NormSq (x₀ - y) < (R / 2) ^ 2 := hx₀
      have h2 : (R / 2) ^ 2 ≤ R2 ^ 2 := by
        dsimp [R]; nlinarith only [hR2_pos]
      linarith
    refine ⟨hx₀_in_Ω, ?_⟩
    intro hx₀S
    rcases hx₀S with ⟨_, ρ, hρ, _, hρ_zero⟩
    set r₀ := min ρ (R / 2)
    have hr₀_pos : 0 < r₀ := lt_min hρ (by linarith)
    have hr₀_lt : r₀ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    -- Triangle inequality in ℝ³: closedBall3 x₀ R ⊆ closedBall3 y (2 R) = closedBall3 y R2 ⊆ Ωtilde
    have hball_sub : closedBall3 x₀ R ⊆ Ωtilde := by
      intro z hz
      apply hR2_sub
      change vec3NormSq (z - y) ≤ R2 ^ 2
      have hadd : z - y = (z - x₀) + (x₀ - y) := by ext i; simp
      have htri : vec3Norm (z - y) ≤ vec3Norm (z - x₀) + vec3Norm (x₀ - y) := by
        rw [hadd]; exact vec3Norm_triangle _ _
      have hz_norm : vec3Norm (z - x₀) ≤ R := by
        have h1 : vec3Norm (z - x₀) ^ 2 ≤ R ^ 2 := by rw [vec3Norm_sq]; exact hz
        nlinarith only [h1, hR_pos, vec3Norm_nonneg (z - x₀)]
      have hx_norm : vec3Norm (x₀ - y) ≤ R / 2 := by
        have h1 : vec3Norm (x₀ - y) ^ 2 < (R / 2) ^ 2 := by rw [vec3Norm_sq]; exact hx₀
        nlinarith only [h1, hR_pos, vec3Norm_nonneg (x₀ - y)]
      have hzy : vec3Norm (z - y) ≤ R2 := by dsimp [R] at *; linarith
      rw [← vec3Norm_sq]
      exact pow_le_pow_left₀ (vec3Norm_nonneg _) hzy 2
    have hr₀_sub : openBall3 x₀ r₀ ⊆ openBall3 x₀ ρ := fun z hz => by
      change vec3NormSq (z - x₀) < ρ ^ 2
      have h1 : r₀ ≤ ρ := min_le_left _ _
      exact lt_of_lt_of_le hz (pow_le_pow_left₀ hr₀_pos.le h1 2)
    have hzero_R := ball_virial_zero_propagation hφ hMC hMoll hr₀_pos hr₀_lt hball_sub
      (hLocInt x₀ R hR_pos hball_sub) (ae_restrict_of_ae_restrict_of_subset hr₀_sub hρ_zero)
    -- Now openBall3 y (R / 2) ⊆ openBall3 x₀ R, contradicting y ∉ S!
    have hy_in_S : y ∈ S := by
      have hsub_open : openBall3 y (R / 2) ⊆ openBall3 x₀ R := by
        intro z hz
        change vec3NormSq (z - x₀) < R ^ 2
        have hadd : z - x₀ = (z - y) + (y - x₀) := by ext i; simp
        have htri : vec3Norm (z - x₀) ≤ vec3Norm (z - y) + vec3Norm (y - x₀) := by
          rw [hadd]; exact vec3Norm_triangle _ _
        have hz_n : vec3Norm (z - y) < R / 2 := by
          have h1 : vec3Norm (z - y) ^ 2 < (R / 2) ^ 2 := by rw [vec3Norm_sq]; exact hz
          nlinarith only [h1, hR_pos, vec3Norm_nonneg (z - y)]
        have hyx_n : vec3Norm (y - x₀) < R / 2 := by
          have hsym : vec3NormSq (y - x₀) = vec3NormSq (x₀ - y) := by
            unfold vec3NormSq dotProduct; simp [Fin.sum_univ_three]; ring
          have h1 : vec3Norm (y - x₀) ^ 2 < (R / 2) ^ 2 := by rw [vec3Norm_sq, hsym]; exact hx₀
          nlinarith only [h1, hR_pos, vec3Norm_nonneg (y - x₀)]
        have hzx : vec3Norm (z - x₀) < R := by linarith
        rw [← vec3Norm_sq]
        nlinarith only [hzx, hR_pos, vec3Norm_nonneg (z - x₀)]
      exact ⟨hyΩ, R / 2, by linarith, hsub_open.trans (openBall3_subset_closedBall3.trans hball_sub),
        ae_restrict_of_ae_restrict_of_subset hsub_open hzero_R⟩
    exact hyNotS hy_in_S
  -- Connectedness forces Ωtilde ⊆ S
  have hΩ_sub_S : Ωtilde ⊆ S := by
    have hcov : Ωtilde ⊆ S ∪ (Ωtilde \ S) := fun x hx => by
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨hx, hxS⟩
    have hne : ¬ (Ωtilde ∩ (Ωtilde \ S)).Nonempty := by
      intro hne2
      have := hConn S (Ωtilde \ S) hS_open hCompl_open hcov hS_nonempty hne2
      rcases this with ⟨z, _, hz1, hz2⟩
      exact hz2.2 hz1
    intro x hx
    by_contra hxNotS
    exact hne ⟨x, hx, hx, hxNotS⟩
  -- Lindelöf countable cover of Ωtilde by open balls on which σtilde = 0 a.e.
  have hcov_ball : ∀ x ∈ Ωtilde, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ y ∂volume.restrict U, σtilde y = 0 := by
    intro x hx
    rcases hΩ_sub_S hx with ⟨_, ρ, hρ, _, hzero⟩
    exact ⟨openBall3 x ρ, isOpen_openBall3 x ρ,
      by simp [openBall3, vec3NormSq, dotProduct]; positivity, hzero⟩
  choose U hU_open hxU hU_zero using hcov_ball
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : Ωtilde => U x.1 x.2) (fun x => hU_open x.1 x.2)
  have hΩ_cov : Ωtilde ⊆ ⋃ x ∈ T, U x.1 x.2 := by
    intro y hy
    have hy1 : y ∈ ⋃ x : Ωtilde, U x.1 x.2 := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU y hy⟩
    rwa [← hT_cov] at hy1
  rw [ae_restrict_iff' hOpen.measurableSet]
  have hnull : volume {y ∈ Ωtilde | σtilde y ≠ 0} = 0 := by
    have hsub_u : {y ∈ Ωtilde | σtilde y ≠ 0} ⊆ ⋃ x ∈ T, {y ∈ U x.1 x.2 | σtilde y ≠ 0} := by
      intro y ⟨hyΩ, hyne⟩
      rcases Set.mem_iUnion₂.mp (hΩ_cov hyΩ) with ⟨x, hxT, hyU⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxT, hyU, hyne⟩
    refine measure_mono_null hsub_u ?_
    rw [measure_biUnion_null_iff hT_count]
    intro x _
    have hz := hU_zero x.1 x.2
    rw [ae_restrict_iff' (hU_open x.1 x.2).measurableSet] at hz
    simpa [ae_iff] using hz
  rw [ae_iff]
  simpa [not_imp_not] using hnull

end GranularArching
