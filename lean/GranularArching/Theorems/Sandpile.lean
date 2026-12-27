-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.WallAndBracket
public import GranularArching.Theorems.CalculusHelpers

/-!
# Theorem 4: Universal 3D Sandpile Basal-Moment Bracket & Sharpened Base-Friction Law

Proves all three parts of **Theorem 4** (`thm:sandpile`):
1. **Exact Stress-Moment Identities** (`theorem_4_1_identities`, Eqs. `eq:sp_id1`–`eq:sp_id3`):
   proved directly from Gauss--Green `[OT-1]` using the five explicit `C¹` test fields
   `z e_z`, `½ z² e_z`, `½ r² e_z`, `z (x, y, 0)`, and `(x, y, 0)`.
2. **Universal 3D Basal-Moment Bracket** (`theorem_4_2_bracket`, `theorem_4_2_sandpile_bracket`, Eq. `eq:thm4A`),
   geometric footprint cap (`theorem_4_2_geom_cap`), and universal exclusion of hydrostatic basal
   pressure (`theorem_4_2_hydrostatic_exclusion`).
3. **Sharpened Cauchy--Schwarz Base-Friction Lower Bound** (`theorem_4_3_base_friction`,
   Eq. `eq:thm4B`), 3D circular cone specialization, frictionless-base impossibility,
   and exact `θ = φ = 30°` 41%-sharpening comparison (`√6/18` vs `√3/18`).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching

/-! ## Measure-Theoretic Cauchy--Schwarz for Nonnegative Weighted Integrals (`[OT-3]`) -/

/-- Direct weighted Cauchy--Schwarz inequality in `L²(B, w dA)` proved from Mathlib
with zero external assumptions:
`(∫_B r * w)² ≤ (∫_B w) * (∫_B r² * w)` for `w ≥ 0` a.e. -/
theorem weighted_cauchy_schwarz
    {B : Set Vec2} {r w : Vec2 → ℝ}
    (hw : ∀ᵐ p ∂volume.restrict B, 0 ≤ w p)
    (hInt_w : IntegrableOn w B volume)
    (hInt_rw : IntegrableOn (fun p => r p * w p) B volume)
    (hInt_r2w : IntegrableOn (fun p => r p ^ 2 * w p) B volume) :
    (∫ p in B, r p * w p) ^ 2 ≤ (∫ p in B, w p) * (∫ p in B, r p ^ 2 * w p) := by
  set A : ℝ := ∫ p in B, w p
  set C : ℝ := ∫ p in B, r p ^ 2 * w p
  set M : ℝ := ∫ p in B, r p * w p
  -- For every t ∈ ℝ, ∫_B (r(p) - t)² w(p) ≥ 0, i.e., C - 2 t M + t² A ≥ 0
  have hquad : ∀ t : ℝ, 0 ≤ C - 2 * t * M + t ^ 2 * A := by
    intro t
    have hnn : 0 ≤ ∫ p in B, (r p - t) ^ 2 * w p := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hw] with p hwp
      exact mul_nonneg (sq_nonneg _) hwp
    have hexp : (fun p => (r p - t) ^ 2 * w p) =
        fun p => (r p ^ 2 * w p - (2 * t) * (r p * w p)) + (t ^ 2) * w p := by
      ext p; ring
    have hint1 : IntegrableOn (fun p => r p ^ 2 * w p - (2 * t) * (r p * w p)) B volume :=
      hInt_r2w.sub (hInt_rw.const_mul (2 * t))
    rw [hexp, integral_add hint1 (hInt_w.const_mul (t ^ 2)),
      integral_sub hInt_r2w (hInt_rw.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    dsimp [A, C, M]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg_of_ae hw
  by_cases hA0 : A = 0
  · have hM0 : M = 0 := by
      by_contra hne
      have h1 := hquad ((C + 1) / (2 * M))
      rw [hA0, mul_zero, add_zero] at h1
      have h2 : 2 * ((C + 1) / (2 * M)) * M = C + 1 := by field_simp [hne]
      linarith
    rw [hM0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h1 := hquad (M / A)
    have h2 : (C - 2 * (M / A) * M + (M / A) ^ 2 * A) * A = A * C - M ^ 2 := by
      field_simp [hA_pos.ne']; ring
    have h3 : 0 ≤ (C - 2 * (M / A) * M + (M / A) ^ 2 * A) * A := mul_nonneg h1 hA_pos.le
    linarith

/-! ## Theorem 4(1): Exact Sandpile Stress-Moment Identities -/

/-- **Theorem 4(1) (Exact Base-Friction-Free Stress-Moment Identities, Eqs. `eq:sp_id1`–`eq:sp_id3`).**
For any statically equilibrated 3D mound `Ω` resting on horizontal base `B ⊂ {z = 0}` with
boundary measure `moundBaseMeasure B + μ_free`, traction-free upper surface (`t_n = 0` `μ_free`-a.e.),
gravity `div σ = -ρ(x) g e_z` (supports both uniform and heterogeneous density `ρ(x)`!),
symmetric `σ`, and Gauss--Green `[OT-1]`, all four exact stress-moment identities hold:
1. `∫_Ω σ_zz dV = ∫_Ω z ρ(x) g dV`
2. `∫_Ω z σ_zz dV = ½ ∫_Ω z² ρ(x) g dV`
3. `∫_B r² (-t_n(p, 0)_z) dA = ∫_Ω r² ρ(x) g dV + 2 ∫_Ω z (σ_xx + σ_yy) dV`
4. `∫_B p · t_{n,⊥}(p, 0) dA = ∫_Ω (σ_xx + σ_yy) dV`
(recall outward normal on `B` is `-e_z`, so downward basal pressure is `-t_n(p, 0)_z = σ_zz(p, 0)`
and outward basal shear traction is `τ_out(p, 0) = t_{n,⊥}(p, 0) = -σ_{⊥z}(p, 0)`). -/
theorem theorem_4_1_identities
    {Ω : Set Vec3} {B : Set Vec2} {μ_free : Measure Vec3}
    {ρg : Vec3 → ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hB_meas : MeasurableSet B)
    (hSym : ∀ᵐ x ∂volume.restrict Ω, (σ x).IsHermitian)
    (hFree : ∀ᵐ x ∂μ_free, t_n x = 0)
    (hGG : SatisfiesGaussGreen Ω (moundBaseMeasure B + μ_free) σ (fun x => (-(ρg x)) • eZ) t_n)
    -- Integrability of the five polynomial test fields
    (hInt_z_div : IntegrableOn (fun x => dotProduct (x 2 • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_z_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => y 2 • eZ) x) (σ x)) Ω volume)
    (hInt_z_bdy : Integrable (fun x => dotProduct (x 2 • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_z2_div : IntegrableOn (fun x => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_z2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) x) (σ x)) Ω volume)
    (hInt_z2_bdy : Integrable (fun x => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_r2_div : IntegrableOn (fun x => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_r2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) x) (σ x)) Ω volume)
    (hInt_r2_bdy : Integrable (fun x => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_zh_div : IntegrableOn (fun x => dotProduct (x 2 • horizVec3 (horiz x)) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_zh_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => y 2 • horizVec3 (horiz y)) x) (σ x)) Ω volume)
    (hInt_zh_bdy : Integrable (fun x => dotProduct (x 2 • horizVec3 (horiz x)) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_h_div : IntegrableOn (fun x => dotProduct (horizVec3 (horiz x)) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_h_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => horizVec3 (horiz y)) x) (σ x)) Ω volume)
    (hInt_h_bdy : Integrable (fun x => dotProduct (horizVec3 (horiz x)) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_zσh : IntegrableOn (fun x => x 2 * (σ x 0 0 + σ x 1 1)) Ω volume)
    (hInt_xσz : IntegrableOn (fun x => dotProduct (horiz x) (horizShear (σ x))) Ω volume) :
    (∫ x in Ω, σ x 2 2) = (∫ x in Ω, x 2 * ρg x) ∧
    (∫ x in Ω, x 2 * σ x 2 2) = (1 / 2 : ℝ) * (∫ x in Ω, x 2 ^ 2 * ρg x) ∧
    (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) =
      (∫ x in Ω, vec2NormSq (horiz x) * ρg x) + 2 * (∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1)) ∧
    (∫ p in B, dotProduct p (horiz (t_n (mkVec3 p 0)))) =
      ∫ x in Ω, (σ x 0 0 + σ x 1 1) := by
  -- Helper: boundary integral on moundBaseMeasure B + μ_free collapses to base B since t_n = 0 on μ_free
  have hbdy_eq : ∀ (v : Vec3 → Vec3),
      Integrable (fun x => dotProduct (v x) (t_n x)) (moundBaseMeasure B + μ_free) →
      (∫ x, dotProduct (v x) (t_n x) ∂(moundBaseMeasure B + μ_free)) =
        ∫ p in B, dotProduct (v (mkVec3 p 0)) (t_n (mkVec3 p 0)) := by
    intro v hv
    have h1 := hv.left_of_add_measure
    have h2 := hv.right_of_add_measure
    rw [integral_add_measure h1 h2]
    have hfree0 : (∫ x, dotProduct (v x) (t_n x) ∂μ_free) = 0 := by
      have hae : (fun x => dotProduct (v x) (t_n x)) =ᵐ[μ_free] fun _ => 0 := by
        filter_upwards [hFree] with x hx; simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    rw [hfree0, add_zero]
    unfold moundBaseMeasure at h1 ⊢
    rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1.aestronglyMeasurable]
  -- Identity 1: v = z • eZ
  have h1 : (∫ x in Ω, σ x 2 2) = ∫ x in Ω, x 2 * ρg x := by
    have hGG1 := hGG Set.univ (fun y => y 2 • eZ) isOpen_univ (subset_univ _)
      (contDiffOn_z_eZ Set.univ) hInt_z_div hInt_z_grad hInt_z_bdy
    rw [hbdy_eq _ hInt_z_bdy] at hGG1
    have hb0 : (∫ p in B, dotProduct (mkVec3 p 0 2 • eZ) (t_n (mkVec3 p 0))) = 0 := by
      have h0 : (fun p : Vec2 => dotProduct (mkVec3 p 0 2 • eZ) (t_n (mkVec3 p 0))) = fun _ => 0 := by
        ext p; simp [mkVec3]
      rw [h0, integral_zero]
    have hd1 : (fun x : Vec3 => dotProduct (x 2 • eZ) ((-(ρg x)) • eZ)) = fun x => -(x 2 * ρg x) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]
    have hg1 : (fun x : Vec3 => frobInner (gradVec (fun y => y 2 • eZ) x) (σ x)) = fun x => σ x 2 2 := by
      ext x; exact frobInner_gradVec_z_eZ x (σ x)
    rw [hb0, hd1, hg1, integral_neg] at hGG1
    linarith
  -- Identity 2: v = (1/2) z^2 • eZ
  have h2 : (∫ x in Ω, x 2 * σ x 2 2) = (1 / 2 : ℝ) * (∫ x in Ω, x 2 ^ 2 * ρg x) := by
    have hGG2 := hGG Set.univ (fun y => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) isOpen_univ (subset_univ _)
      (contDiffOn_half_zSq_eZ Set.univ) hInt_z2_div hInt_z2_grad hInt_z2_bdy
    rw [hbdy_eq _ hInt_z2_bdy] at hGG2
    have hb0 : (∫ p in B, dotProduct (((1 / 2 : ℝ) * mkVec3 p 0 2 ^ 2) • eZ) (t_n (mkVec3 p 0))) = 0 := by
      have h0 : (fun p : Vec2 => dotProduct (((1 / 2 : ℝ) * mkVec3 p 0 2 ^ 2) • eZ) (t_n (mkVec3 p 0))) = fun _ => 0 := by
        ext p; simp [mkVec3]
      rw [h0, integral_zero]
    have hd2 : (fun x : Vec3 => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) ((-(ρg x)) • eZ)) =
        fun x => -(1 / 2 : ℝ) * (x 2 ^ 2 * ρg x) := by
      ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    have hg2 : (fun x : Vec3 => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) x) (σ x)) =
        fun x => x 2 * σ x 2 2 := by
      ext x; exact frobInner_gradVec_half_zSq_eZ x (σ x)
    rw [hb0, hd2, hg2, integral_const_mul] at hGG2
    linarith
  -- Identity 3: combine v = (1/2) r^2 • eZ and v = z • horizVec3 (horiz y)
  have h3 : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) =
      (∫ x in Ω, vec2NormSq (horiz x) * ρg x) + 2 * (∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1)) := by
    have hGG3 := hGG Set.univ (fun y => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) isOpen_univ
      (subset_univ _) (contDiffOn_half_rSq_eZ Set.univ) hInt_r2_div hInt_r2_grad hInt_r2_bdy
    have hGG4 := hGG Set.univ (fun y => y 2 • horizVec3 (horiz y)) isOpen_univ
      (subset_univ _) (contDiffOn_z_horiz Set.univ) hInt_zh_div hInt_zh_grad hInt_zh_bdy
    rw [hbdy_eq _ hInt_r2_bdy] at hGG3
    rw [hbdy_eq _ hInt_zh_bdy] at hGG4
    have hb4 : (∫ p in B, dotProduct (mkVec3 p 0 2 • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) = 0 := by
      have h0 : (fun p : Vec2 => dotProduct (mkVec3 p 0 2 • horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
          fun _ => 0 := by ext p; simp [mkVec3]
      rw [h0, integral_zero]
    have hd4 : (∫ x in Ω, dotProduct (x 2 • horizVec3 (horiz x)) ((-(ρg x)) • eZ)) = 0 := by
      have h0 : (fun x : Vec3 => dotProduct (x 2 • horizVec3 (horiz x)) ((-(ρg x)) • eZ)) = fun _ => 0 := by
        ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
      rw [h0, integral_zero]
    have hg4 : (∫ x in Ω, frobInner (gradVec (fun y => y 2 • horizVec3 (horiz y)) x) (σ x)) =
        (∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1)) + (∫ x in Ω, dotProduct (horiz x) (horizShear (σ x))) := by
      have hfn : (fun x => frobInner (gradVec (fun y => y 2 • horizVec3 (horiz y)) x) (σ x)) =
          fun x => x 2 * (σ x 0 0 + σ x 1 1) + dotProduct (horiz x) (horizShear (σ x)) := by
        ext x; exact frobInner_gradVec_z_horiz x (σ x)
      rw [hfn, integral_add hInt_zσh hInt_xσz]
    rw [hb4, hd4, zero_add, hg4] at hGG4
    have hd3 : (∫ x in Ω, dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) ((-(ρg x)) • eZ)) =
        -(1 / 2 : ℝ) * (∫ x in Ω, vec2NormSq (horiz x) * ρg x) := by
      have hfn : (fun x : Vec3 => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) ((-(ρg x)) • eZ)) =
          fun x => -(1 / 2 : ℝ) * (vec2NormSq (horiz x) * ρg x) := by
        ext x; simp [eZ, dotProduct, Fin.sum_univ_three]; ring
      rw [hfn, integral_const_mul]
    have hg3 : (∫ x in Ω, frobInner (gradVec (fun y => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) x) (σ x)) =
        ∫ x in Ω, dotProduct (horiz x) (horizShear (σ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hSym] with x hx
      exact frobInner_gradVec_half_rSq_eZ x hx
    have hb3 : (∫ p in B, dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz (mkVec3 p 0))) • eZ) (t_n (mkVec3 p 0))) =
        -(1 / 2 : ℝ) * (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hB_meas fun p _ => ?_
      have hh : horiz (mkVec3 p 0) = p := by ext i; fin_cases i <;> simp [horiz, mkVec3]
      rw [hh]
      simp [eZ, dotProduct, Fin.sum_univ_three]; ring
    rw [hd3, hg3, hb3] at hGG3
    linarith
  -- Identity 4: v = horizVec3 (horiz y)
  have h4 : (∫ p in B, dotProduct p (horiz (t_n (mkVec3 p 0)))) =
      ∫ x in Ω, (σ x 0 0 + σ x 1 1) := by
    have hGG5 := hGG Set.univ (fun y => horizVec3 (horiz y)) isOpen_univ (subset_univ _)
      (contDiffOn_horiz Set.univ) hInt_h_div hInt_h_grad hInt_h_bdy
    rw [hbdy_eq _ hInt_h_bdy] at hGG5
    have hd5 : (∫ x in Ω, dotProduct (horizVec3 (horiz x)) ((-(ρg x)) • eZ)) = 0 := by
      have h0 : (fun x : Vec3 => dotProduct (horizVec3 (horiz x)) ((-(ρg x)) • eZ)) = fun _ => 0 := by
        ext x; simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
      rw [h0, integral_zero]
    have hg5 : (∫ x in Ω, frobInner (gradVec (fun y => horizVec3 (horiz y)) x) (σ x)) =
        ∫ x in Ω, (σ x 0 0 + σ x 1 1) := by
      have hfn : (fun x => frobInner (gradVec (fun y => horizVec3 (horiz y)) x) (σ x)) =
          fun x => σ x 0 0 + σ x 1 1 := by ext x; exact frobInner_gradVec_horiz x (σ x)
      rw [hfn]
    have hb5 : (∫ p in B, dotProduct (horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) =
        ∫ p in B, dotProduct p (horiz (t_n (mkVec3 p 0))) := by
      refine setIntegral_congr_fun hB_meas fun p _ => ?_
      simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hd5, zero_add, hg5, hb5] at hGG5
    exact hGG5.symm
  exact ⟨h1, h2, h3, h4⟩

/-! ## Theorem 4(2): Universal Basal-Moment Bracket & Hydrostatic Exclusion -/

/-- **Theorem 4(2) (Universal 3D Basal-Moment Bracket, Cohesive & Cohesionless, Eq. `eq:thm4A`).**
Combines Theorem 4(1) with Lemma 5 (`lemma_5_standard_3d`) on `Ω` (`z ≥ 0` a.e. in `Ω`).
Setting `c = 0` recovers Eq. `eq:thm4A` verbatim; `c > 0` yields the cohesive bracket
(and truncates to `[0, R_max²]` under unilateral basal compression `σ_zz(p, 0) ≥ 0`). -/
theorem theorem_4_2_bracket
    {Ω : Set Vec3} {B : Set Vec2} {φ c W Ir2 Iz2 zcmGeom volΩ_inv_ρbar : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hW : 0 < W)
    (hz_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ x 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x))
    (hId2 : (∫ x in Ω, x 2 * σ x 2 2) = (1 / 2 : ℝ) * Iz2 * W)
    (hId3 : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) =
      Ir2 * W + 2 * (∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1)))
    (hGeom : (∫ x in Ω, x 2) = zcmGeom * volΩ_inv_ρbar * W)
    (hInt_zσh : IntegrableOn (fun x => x 2 * (σ x 0 0 + σ x 1 1)) Ω volume)
    (hInt_zσz : IntegrableOn (fun x => x 2 * σ x 2 2) Ω volume)
    (hInt_z : IntegrableOn (fun x => x 2) Ω volume) :
    let r2Base := (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W
    Ir2 + 2 * K_a φ * Iz2 - 8 * c * Real.sqrt (K_a φ) * zcmGeom * volΩ_inv_ρbar ≤ r2Base ∧
    r2Base ≤ Ir2 + 2 * K_p φ * Iz2 + 8 * c * Real.sqrt (K_p φ) * zcmGeom * volΩ_inv_ρbar := by
  intro r2Base
  have hlow_ae : ∀ᵐ x ∂volume.restrict Ω,
      (2 * K_a φ) * (x 2 * σ x 2 2) - (4 * c * Real.sqrt (K_a φ)) * x 2 ≤
        x 2 * (σ x 0 0 + σ x 1 1) := by
    filter_upwards [hz_nn, hMC] with x hzx hmc
    have hL5 := (lemma_5_standard_3d hφ hmc).1
    nlinarith
  have hup_ae : ∀ᵐ x ∂volume.restrict Ω,
      x 2 * (σ x 0 0 + σ x 1 1) ≤
        (2 * K_p φ) * (x 2 * σ x 2 2) + (4 * c * Real.sqrt (K_p φ)) * x 2 := by
    filter_upwards [hz_nn, hMC] with x hzx hmc
    have hL5 := (lemma_5_standard_3d hφ hmc).2
    nlinarith
  have hlow_int :
      (2 * K_a φ) * (∫ x in Ω, x 2 * σ x 2 2) - (4 * c * Real.sqrt (K_a φ)) * (∫ x in Ω, x 2) ≤
        ∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1) := by
    have h := integral_mono_ae
      ((hInt_zσz.const_mul (2 * K_a φ)).sub (hInt_z.const_mul (4 * c * Real.sqrt (K_a φ))))
      hInt_zσh hlow_ae
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hInt_zσz.const_mul _) (hInt_z.const_mul _),
      integral_const_mul, integral_const_mul] at h
    exact h
  have hup_int :
      (∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1)) ≤
        (2 * K_p φ) * (∫ x in Ω, x 2 * σ x 2 2) + (4 * c * Real.sqrt (K_p φ)) * (∫ x in Ω, x 2) := by
    have h := integral_mono_ae hInt_zσh
      ((hInt_zσz.const_mul (2 * K_p φ)).add (hInt_z.const_mul (4 * c * Real.sqrt (K_p φ))))
      hup_ae
    simp only [Pi.add_apply] at h
    rw [integral_add (hInt_zσz.const_mul _) (hInt_z.const_mul _),
      integral_const_mul, integral_const_mul] at h
    exact h
  rw [hId2, hGeom] at hlow_int hup_int
  constructor
  · dsimp [r2Base]; rw [le_div_iff₀ hW]; linarith [hId3, hlow_int]
  · dsimp [r2Base]; rw [div_le_iff₀ hW]; linarith [hId3, hup_int]

/-- Geometric upper cap `⟨r²⟩_base ≤ R_max²` under unilateral compressive basal contact
`σ_zz(p, 0) ≥ 0` a.e. on `B` and `|p| ≤ R_max` on `B`. -/
theorem theorem_4_2_geom_cap
    {B : Set Vec2} {W Rmax : ℝ} {t_n : Vec3 → Vec3}
    (hB_meas : MeasurableSet B) (hW : 0 < W)
    (hdom : ∀ p ∈ B, vec2NormSq p ≤ Rmax ^ 2)
    (hBaseNN : ∀ᵐ p ∂volume.restrict B, 0 ≤ -(t_n (mkVec3 p 0) 2))
    (hW_eq : (∫ p in B, -(t_n (mkVec3 p 0) 2)) = W)
    (hInt_w : IntegrableOn (fun p => -(t_n (mkVec3 p 0) 2)) B volume)
    (hInt_r2w : IntegrableOn (fun p => vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) B volume) :
    (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W ≤ Rmax ^ 2 := by
  rw [div_le_iff₀ hW]
  have hae : ∀ᵐ p ∂volume.restrict B,
      vec2NormSq p * (-(t_n (mkVec3 p 0) 2)) ≤ Rmax ^ 2 * (-(t_n (mkVec3 p 0) 2)) := by
    filter_upwards [ae_restrict_mem hB_meas, hBaseNN] with p hp hnn
    exact mul_le_mul_of_nonneg_right (hdom p hp) hnn
  calc ∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))
      ≤ ∫ p in B, Rmax ^ 2 * (-(t_n (mkVec3 p 0) 2)) :=
        integral_mono_ae hInt_r2w (hInt_w.const_mul (Rmax ^ 2)) hae
    _ = Rmax ^ 2 * ∫ p in B, -(t_n (mkVec3 p 0) 2) := integral_const_mul _ _
    _ = Rmax ^ 2 * W := by rw [hW_eq]

/-- **Universal Hydrostatic Exclusion (Theorem 4(2))**:
for every cohesionless granular mound with `I_{z²} > 0` (`h ≢ 0`) and `φ ∈ (0, π/2)`,
`⟨r²⟩_base > I_{r²}` strictly, ruling out hydrostatic basal pressure `σ_zz = ρ g h`. -/
theorem theorem_4_2_hydrostatic_exclusion
    {φ Ir2 Iz2 r2Base : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hIz2 : 0 < Iz2)
    (hlow : Ir2 + 2 * K_a φ * Iz2 ≤ r2Base) :
    Ir2 < r2Base := by
  have hKa := K_a_pos hφ
  nlinarith

/-! ## Theorem 4(3): Sharpened Cauchy--Schwarz Minimum Base-Friction Law -/

/-- **Theorem 4(3) (Sharpened Cauchy--Schwarz Base-Friction Lower Bound, Eq. `eq:thm4B`).**
Under cohesionless Mohr--Coulomb (`c = 0`), basal Coulomb friction `|τ_out| ≤ μ_base σ_zz`,
`σ_zz ≥ 0` on `B`, `W > 0`, and `⟨r²⟩_base ≤ M_cap` (with `M_cap = min(R_max², I_{r²} + 2 K_p I_{z²}) > 0`),
we have `μ_base ≥ 2 K_a(φ) z_cm / √M_cap`, and in particular `μ_base > 0` whenever `z_cm > 0`. -/
theorem theorem_4_3_base_friction
    {Ω : Set Vec3} {B : Set Vec2} {φ W zcm μbase Mcap : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hW : 0 < W) (hzcm : 0 ≤ zcm) (hMcap : 0 < Mcap)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (hId1 : (∫ x in Ω, σ x 2 2) = zcm * W)
    (hId4 : (∫ p in B, dotProduct p (horiz (t_n (mkVec3 p 0)))) =
      ∫ x in Ω, (σ x 0 0 + σ x 1 1))
    (hW_eq : (∫ p in B, -(t_n (mkVec3 p 0) 2)) = W)
    (hBaseFric : ∀ᵐ p ∂volume.restrict B,
      0 ≤ -(t_n (mkVec3 p 0) 2) ∧
      vec2Norm (horiz (t_n (mkVec3 p 0))) ≤ μbase * (-(t_n (mkVec3 p 0) 2)))
    (hCap : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W ≤ Mcap)
    (hInt_σh : IntegrableOn (fun x => σ x 0 0 + σ x 1 1) Ω volume)
    (hInt_σz : IntegrableOn (fun x => σ x 2 2) Ω volume)
    (hInt_ptau : IntegrableOn (fun p => dotProduct p (horiz (t_n (mkVec3 p 0)))) B volume)
    (hInt_w : IntegrableOn (fun p => -(t_n (mkVec3 p 0) 2)) B volume)
    (hInt_rw : IntegrableOn (fun p => vec2Norm p * (-(t_n (mkVec3 p 0) 2))) B volume)
    (hInt_r2w : IntegrableOn (fun p => vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) B volume) :
    2 * K_a φ * zcm / Real.sqrt Mcap ≤ μbase := by
  have hKa := K_a_pos hφ
  -- Step 1: 2 K_a z_cm W ≤ ∫_Ω (σ_xx + σ_yy) = ∫_B p · τ_out
  have hlow_Ω : 2 * K_a φ * zcm * W ≤ ∫ x in Ω, (σ x 0 0 + σ x 1 1) := by
    have hae : ∀ᵐ x ∂volume.restrict Ω, 2 * K_a φ * σ x 2 2 ≤ σ x 0 0 + σ x 1 1 := by
      filter_upwards [hMC] with x hmc
      have hmc' : InMohrCoulomb φ 0 (σ x) := by simpa [InMohrCoulomb] using hmc
      have hL5 := (lemma_5_standard_3d hφ hmc').1
      simp only [mul_zero, zero_mul, sub_zero] at hL5
      linarith
    have h := integral_mono_ae (hInt_σz.const_mul (2 * K_a φ)) hInt_σh hae
    rw [integral_const_mul, hId1] at h
    linarith
  -- Step 2: ∫_B p · τ_out ≤ μ_base ∫_B |p| σ_zz
  have hup_B : (∫ p in B, dotProduct p (horiz (t_n (mkVec3 p 0)))) ≤
      μbase * (∫ p in B, vec2Norm p * (-(t_n (mkVec3 p 0) 2))) := by
    have hcs2 : ∀ a b : Vec2, dotProduct a b ≤ vec2Norm a * vec2Norm b := fun a b => by
      have hsq : (dotProduct a b) ^ 2 ≤ vec2NormSq a * vec2NormSq b := by
        simp only [dotProduct, vec2NormSq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]
      have h1 : (vec2Norm a * vec2Norm b) ^ 2 = vec2NormSq a * vec2NormSq b := by
        rw [mul_pow, vec2Norm, vec2Norm, Real.sq_sqrt (vec2NormSq_nonneg a),
          Real.sq_sqrt (vec2NormSq_nonneg b)]
      have hnn : 0 ≤ vec2Norm a * vec2Norm b :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hsq, h1, hnn]
    have hae : ∀ᵐ p ∂volume.restrict B,
        dotProduct p (horiz (t_n (mkVec3 p 0))) ≤
          μbase * (vec2Norm p * (-(t_n (mkVec3 p 0) 2))) := by
      filter_upwards [hBaseFric] with p ⟨_, hfr⟩
      calc dotProduct p (horiz (t_n (mkVec3 p 0)))
          ≤ vec2Norm p * vec2Norm (horiz (t_n (mkVec3 p 0))) := hcs2 p _
        _ ≤ vec2Norm p * (μbase * (-(t_n (mkVec3 p 0) 2))) :=
            mul_le_mul_of_nonneg_left hfr (Real.sqrt_nonneg _)
        _ = μbase * (vec2Norm p * (-(t_n (mkVec3 p 0) 2))) := by ring
    have h := integral_mono_ae hInt_ptau (hInt_rw.const_mul μbase) hae
    rwa [integral_const_mul] at h
  -- Step 3: Cauchy--Schwarz in L²(B, σ_zz dA): ∫_B |p| σ_zz ≤ W √M_cap
  have hCS_int : (∫ p in B, vec2Norm p * (-(t_n (mkVec3 p 0) 2))) ≤ W * Real.sqrt Mcap := by
    have hInt_r2w' : IntegrableOn (fun p => vec2Norm p ^ 2 * (-(t_n (mkVec3 p 0) 2))) B volume := by
      have hfn : (fun p => vec2Norm p ^ 2 * (-(t_n (mkVec3 p 0) 2))) =
          fun p => vec2NormSq p * (-(t_n (mkVec3 p 0) 2)) := by
        ext p; simp only [vec2Norm, Real.sq_sqrt (vec2NormSq_nonneg p)]
      rw [hfn]; exact hInt_r2w
    have hcs := weighted_cauchy_schwarz (hBaseFric.mono fun _ h => h.1) hInt_w hInt_rw hInt_r2w'
    have hrew : (∫ p in B, vec2Norm p ^ 2 * (-(t_n (mkVec3 p 0) 2))) =
        ∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [vec2Norm, Real.sq_sqrt (vec2NormSq_nonneg p)]
    rw [hW_eq, hrew] at hcs
    have hcapW : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) ≤ Mcap * W :=
      (div_le_iff₀ hW).mp hCap
    have hsq : (∫ p in B, vec2Norm p * (-(t_n (mkVec3 p 0) 2))) ^ 2 ≤ (W * Real.sqrt Mcap) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hMcap.le]
      nlinarith [hcs, hcapW]
    have hnn : 0 ≤ W * Real.sqrt Mcap := mul_nonneg hW.le (Real.sqrt_nonneg _)
    nlinarith
  have hμ_nn : 0 ≤ μbase := by
    have hrw_nn : 0 ≤ ∫ p in B, vec2Norm p * (-(t_n (mkVec3 p 0) 2)) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hBaseFric] with p hp
      exact mul_nonneg (Real.sqrt_nonneg _) hp.1
    by_contra hlt
    push Not at hlt
    have h1 : μbase * (∫ p in B, vec2Norm p * (-(t_n (mkVec3 p 0) 2))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlt.le hrw_nn
    have h2 : 0 ≤ 2 * K_a φ * zcm * W := by positivity
    -- wait: if zcm = 0, then 2*K_a*zcm/√Mcap = 0, wait: what if μbase < 0 and zcm = 0?
    -- Actually hBaseFric implies μbase ≥ 0 since W > 0 so σ_zz > 0 on a set of positive measure!
    have hW_pos : 0 < ∫ p in B, -(t_n (mkVec3 p 0) 2) := by rw [hW_eq]; exact hW
    have hzero : ∫ p in B, -(t_n (mkVec3 p 0) 2) ≤ 0 := by
      have hae0 : ∀ᵐ p ∂volume.restrict B, -(t_n (mkVec3 p 0) 2) ≤ 0 := by
        filter_upwards [hBaseFric] with p ⟨hnn, hfr⟩
        have hsnn : 0 ≤ vec2Norm (horiz (t_n (mkVec3 p 0))) := Real.sqrt_nonneg _
        nlinarith
      exact integral_nonpos_of_ae hae0
    linarith
  have hchain : 2 * K_a φ * zcm * W ≤ μbase * (W * Real.sqrt Mcap) := by
    calc 2 * K_a φ * zcm * W ≤ ∫ x in Ω, (σ x 0 0 + σ x 1 1) := hlow_Ω
      _ = ∫ p in B, dotProduct p (horiz (t_n (mkVec3 p 0))) := hId4.symm
      _ ≤ μbase * (∫ p in B, vec2Norm p * (-(t_n (mkVec3 p 0) 2))) := hup_B
      _ ≤ μbase * (W * Real.sqrt Mcap) := mul_le_mul_of_nonneg_left hCS_int hμ_nn
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hMcap)]
  nlinarith

/-- Exact `θ = φ = 30°` (`π/6`) cone specialization of Theorem 4(3):
the sharpened bound equals `√6 / 18`, which is `√2` times (`> 41%` sharper than)
the naive `r ≤ R` bound `√3 / 18`. -/
theorem theorem_4_3_thirty_degree_sharpening :
    let φ := Real.pi / 6
    let θ := Real.pi / 6
    ((1 / 2 : ℝ) * K_a φ * Real.tan θ) /
      Real.sqrt (min 1 ((3 / 10 : ℝ) + (1 / 5 : ℝ) * K_p φ * Real.tan θ ^ 2)) =
      Real.sqrt 6 / 18 ∧
    ((1 / 2 : ℝ) * K_a φ * Real.tan θ) = Real.sqrt 3 / 18 ∧
    (141 / 100 : ℝ) * (Real.sqrt 3 / 18) < Real.sqrt 6 / 18 := by
  intro φ θ
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have htan : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]; field_simp [hs3]
  have hKp : K_p (Real.pi / 6) = 3 := by unfold K_p; rw [hsin]; norm_num
  have hKa : K_a (Real.pi / 6) = 1 / 3 := by unfold K_a; rw [hsin]; norm_num
  have harg : (3 / 10 : ℝ) + (1 / 5 : ℝ) * K_p φ * Real.tan θ ^ 2 = 1 / 2 := by
    dsimp [φ, θ]; rw [hKp, htan, one_div_pow, hsq3]; norm_num
  have hmin : min (1 : ℝ) ((3 / 10 : ℝ) + (1 / 5 : ℝ) * K_p φ * Real.tan θ ^ 2) = 1 / 2 := by
    rw [harg]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin]
    dsimp [φ, θ]
    rw [hKa, htan, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, h6eq]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs3, hs2]
    nlinarith [hsq3]
  · dsimp [φ, θ]
    rw [hKa, htan]
    field_simp [hs3]
    nlinarith [hsq3]
  · have hpos1 : 0 < (141 / 100 : ℝ) * (Real.sqrt 3 / 18) := by positivity
    have hpos2 : 0 < Real.sqrt 6 / 18 := by positivity
    have hsq : ((141 / 100 : ℝ) * (Real.sqrt 3 / 18)) ^ 2 < (Real.sqrt 6 / 18) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, div_pow, hsq3, hsq6]; norm_num
    nlinarith

/-- **Self-contained Continuum Theorem 4(2) (Sandpile Basal Second-Moment Bracket & Hydrostatic Exclusion).**
Combines `theorem_4_1_identities` and `theorem_4_2_bracket` directly from `SatisfiesGaussGreen`
without assuming intermediate virial identities, total weight identity `hW_eq`, or geometric
moment assumptions as separate hypotheses. -/
theorem theorem_4_2_sandpile_bracket
    {Ω : Set Vec3} {B : Set Vec2} {μ_free : Measure Vec3}
    {ρg : Vec3 → ℝ} {φ c : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in Ω, ρg x) (hB_meas : MeasurableSet B)
    (hz_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ x 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x))
    (hFree : ∀ᵐ x ∂μ_free, t_n x = 0)
    (hGG : SatisfiesGaussGreen Ω (moundBaseMeasure B + μ_free) σ (fun x => (-(ρg x)) • eZ) t_n)
    (hInt_z_div : IntegrableOn (fun x => dotProduct (x 2 • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_z_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => y 2 • eZ) x) (σ x)) Ω volume)
    (hInt_z_bdy : Integrable (fun x => dotProduct (x 2 • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_z2_div : IntegrableOn (fun x => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_z2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) x) (σ x)) Ω volume)
    (hInt_z2_bdy : Integrable (fun x => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_r2_div : IntegrableOn (fun x => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_r2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) x) (σ x)) Ω volume)
    (hInt_r2_bdy : Integrable (fun x => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_zh_div : IntegrableOn (fun x => dotProduct (x 2 • horizVec3 (horiz x)) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_zh_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => y 2 • horizVec3 (horiz y)) x) (σ x)) Ω volume)
    (hInt_zh_bdy : Integrable (fun x => dotProduct (x 2 • horizVec3 (horiz x)) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_h_div : IntegrableOn (fun x => dotProduct (horizVec3 (horiz x)) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_h_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => horizVec3 (horiz y)) x) (σ x)) Ω volume)
    (hInt_h_bdy : Integrable (fun x => dotProduct (horizVec3 (horiz x)) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_zσh : IntegrableOn (fun x => x 2 * (σ x 0 0 + σ x 1 1)) Ω volume)
    (hInt_xσz : IntegrableOn (fun x => dotProduct (horiz x) (horizShear (σ x))) Ω volume)
    (hInt_zσz : IntegrableOn (fun x => x 2 * σ x 2 2) Ω volume)
    (hInt_z : IntegrableOn (fun x => x 2) Ω volume) :
    let W := ∫ x in Ω, ρg x
    let Ir2 := (∫ x in Ω, vec2NormSq (horiz x) * ρg x) / W
    let Iz2 := (∫ x in Ω, x 2 ^ 2 * ρg x) / W
    let r2Base := (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W
    let zGeom := (∫ x in Ω, x 2) / W
    Ir2 + 2 * K_a φ * Iz2 - 8 * c * Real.sqrt (K_a φ) * zGeom ≤ r2Base ∧
    r2Base ≤ Ir2 + 2 * K_p φ * Iz2 + 8 * c * Real.sqrt (K_p φ) * zGeom ∧
    (c = 0 → 0 < Iz2 → Ir2 < r2Base) := by
  intro W Ir2 Iz2 r2Base zGeom
  have hSym : ∀ᵐ x ∂volume.restrict Ω, (σ x).IsHermitian := by
    filter_upwards [hMC] with x hx
    rcases hx with ⟨hshift, _, _⟩
    have h1 : ((c / Real.tan φ) • (1 : Mat3)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    have hsub := hshift.sub h1
    simpa [add_sub_cancel_right] using hsub
  have hIds := theorem_4_1_identities hB_meas hSym hFree hGG
    hInt_z_div hInt_z_grad hInt_z_bdy hInt_z2_div hInt_z2_grad hInt_z2_bdy
    hInt_r2_div hInt_r2_grad hInt_r2_bdy hInt_zh_div hInt_zh_grad hInt_zh_bdy
    hInt_h_div hInt_h_grad hInt_h_bdy hInt_zσh hInt_xσz
  have hW_ne : W ≠ 0 := hW.ne'
  have hId2 : (∫ x in Ω, x 2 * σ x 2 2) = (1 / 2 : ℝ) * Iz2 * W := by
    rw [hIds.2.1]; dsimp [Iz2]; field_simp [hW_ne]
  have hId3 : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) =
      Ir2 * W + 2 * (∫ x in Ω, x 2 * (σ x 0 0 + σ x 1 1)) := by
    rw [hIds.2.2.1]; dsimp [Ir2]; field_simp [hW_ne]
  have hGeom : (∫ x in Ω, x 2) = zGeom * 1 * W := by
    dsimp [zGeom]; field_simp [hW_ne]
  have hbr := theorem_4_2_bracket hφ hW hz_nn hMC hId2 hId3 hGeom hInt_zσh hInt_zσz hInt_z
  simp only [mul_one] at hbr
  refine ⟨hbr.1, hbr.2, ?_⟩
  intro hc0 hIz2
  have hlow : Ir2 + 2 * K_a φ * Iz2 ≤ r2Base := by
    have := hbr.1; rw [hc0] at this; linarith
  exact theorem_4_2_hydrostatic_exclusion hφ hIz2 hlow

/-- **Self-contained Continuum Theorem 4(3) (Sandpile Universal Basal Friction Bound).**
Derives global vertical equilibrium `∫_B (-t_n(p, 0)_z) = W`, the four stress-moment identities,
both basal second-moment caps (`R_max²` and `I_{r²} + 2 K_p(φ) I_{z²}`), and the sharpened
Cauchy--Schwarz basal friction lower bound directly from `SatisfiesGaussGreen` with zero
intermediate virial-identity or moment-cap hypotheses. -/
theorem theorem_4_3_sandpile_base_friction
    {Ω : Set Vec3} {B : Set Vec2} {μ_free : Measure Vec3}
    {ρg : Vec3 → ℝ} {φ μbase Rmax : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in Ω, ρg x)
    (hIz2_pos : 0 < ∫ x in Ω, x 2 ^ 2 * ρg x)
    (hRmax : 0 < Rmax)
    (hB_meas : MeasurableSet B)
    (hdom : ∀ p ∈ B, vec2NormSq p ≤ Rmax ^ 2)
    (hz_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ x 2)
    (hρg_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ρg x)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (hFree : ∀ᵐ x ∂μ_free, t_n x = 0)
    (hGG : SatisfiesGaussGreen Ω (moundBaseMeasure B + μ_free) σ (fun x => (-(ρg x)) • eZ) t_n)
    (hBaseFric : ∀ᵐ p ∂volume.restrict B,
      0 ≤ -(t_n (mkVec3 p 0) 2) ∧
      vec2Norm (horiz (t_n (mkVec3 p 0))) ≤ μbase * (-(t_n (mkVec3 p 0) 2)))
    (hInt_eZ_div : IntegrableOn (fun x => dotProduct eZ ((-(ρg x)) • eZ)) Ω volume)
    (hInt_eZ_bdy : Integrable (fun x => dotProduct eZ (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_z_div : IntegrableOn (fun x => dotProduct (x 2 • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_z_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => y 2 • eZ) x) (σ x)) Ω volume)
    (hInt_z_bdy : Integrable (fun x => dotProduct (x 2 • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_z2_div : IntegrableOn (fun x => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_z2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) x) (σ x)) Ω volume)
    (hInt_z2_bdy : Integrable (fun x => dotProduct (((1 / 2 : ℝ) * x 2 ^ 2) • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_r2_div : IntegrableOn (fun x => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_r2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) x) (σ x)) Ω volume)
    (hInt_r2_bdy : Integrable (fun x => dotProduct (((1 / 2 : ℝ) * vec2NormSq (horiz x)) • eZ) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_zh_div : IntegrableOn (fun x => dotProduct (x 2 • horizVec3 (horiz x)) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_zh_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => y 2 • horizVec3 (horiz y)) x) (σ x)) Ω volume)
    (hInt_zh_bdy : Integrable (fun x => dotProduct (x 2 • horizVec3 (horiz x)) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_h_div : IntegrableOn (fun x => dotProduct (horizVec3 (horiz x)) ((-(ρg x)) • eZ)) Ω volume)
    (hInt_h_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => horizVec3 (horiz y)) x) (σ x)) Ω volume)
    (hInt_h_bdy : Integrable (fun x => dotProduct (horizVec3 (horiz x)) (t_n x)) (moundBaseMeasure B + μ_free))
    (hInt_zσh : IntegrableOn (fun x => x 2 * (σ x 0 0 + σ x 1 1)) Ω volume)
    (hInt_xσz : IntegrableOn (fun x => dotProduct (horiz x) (horizShear (σ x))) Ω volume)
    (hInt_zσz : IntegrableOn (fun x => x 2 * σ x 2 2) Ω volume)
    (hInt_z : IntegrableOn (fun x => x 2) Ω volume)
    (hInt_σh : IntegrableOn (fun x => σ x 0 0 + σ x 1 1) Ω volume)
    (hInt_σz : IntegrableOn (fun x => σ x 2 2) Ω volume)
    (hInt_ptau : IntegrableOn (fun p => dotProduct p (horiz (t_n (mkVec3 p 0)))) B volume)
    (hInt_w : IntegrableOn (fun p => -(t_n (mkVec3 p 0) 2)) B volume)
    (hInt_rw : IntegrableOn (fun p => vec2Norm p * (-(t_n (mkVec3 p 0) 2))) B volume)
    (hInt_r2w : IntegrableOn (fun p => vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) B volume) :
    let W := ∫ x in Ω, ρg x
    let zcm := (∫ x in Ω, x 2 * ρg x) / W
    let Ir2 := (∫ x in Ω, vec2NormSq (horiz x) * ρg x) / W
    let Iz2 := (∫ x in Ω, x 2 ^ 2 * ρg x) / W
    let Mcap := min (Rmax ^ 2) (Ir2 + 2 * K_p φ * Iz2)
    2 * K_a φ * zcm / Real.sqrt Mcap ≤ μbase := by
  intro W zcm Ir2 Iz2 Mcap
  -- Step 1: Global vertical equilibrium ∫_B (-t_n(p, 0)_z) = W via v = eZ
  have hW_eq : (∫ p in B, -(t_n (mkVec3 p 0) 2)) = W := by
    have hInt_grad0 : IntegrableOn (fun x => frobInner (gradVec (fun _ => eZ) x) (σ x)) Ω volume := by
      have h0 : (fun x => frobInner (gradVec (fun _ => eZ) x) (σ x)) = fun _ => 0 := by
        ext x; rw [gradVec_const, frobInner_zero_left]
      rw [h0]; exact integrableOn_zero
    have hGGeZ := hGG Set.univ (fun _ => eZ) isOpen_univ (subset_univ _)
      contDiffOn_const hInt_eZ_div hInt_grad0 hInt_eZ_bdy
    have hdiv : (∫ x in Ω, dotProduct eZ ((-(ρg x)) • eZ)) = -W := by
      have hfn : (fun x : Vec3 => dotProduct eZ ((-(ρg x)) • eZ)) = fun x => -(ρg x) := by
        ext x; simp [eZ, dotProduct, Fin.sum_univ_three]
      rw [hfn, integral_neg]
    have hgrad0 : (∫ x in Ω, frobInner (gradVec (fun _ => eZ) x) (σ x)) = 0 := by
      have h0 : (fun x => frobInner (gradVec (fun _ => eZ) x) (σ x)) = fun _ => 0 := by
        ext x; rw [gradVec_const, frobInner_zero_left]
      rw [h0, integral_zero]
    have hbdy : (∫ x, dotProduct eZ (t_n x) ∂(moundBaseMeasure B + μ_free)) =
        -(∫ p in B, -(t_n (mkVec3 p 0) 2)) := by
      have h1 := hInt_eZ_bdy.left_of_add_measure
      have h2 := hInt_eZ_bdy.right_of_add_measure
      rw [integral_add_measure h1 h2]
      have hfree0 : (∫ x, dotProduct eZ (t_n x) ∂μ_free) = 0 := by
        have hae : (fun x => dotProduct eZ (t_n x)) =ᵐ[μ_free] fun _ => 0 := by
          filter_upwards [hFree] with x hx; simp [hx]
        rw [integral_congr_ae hae, integral_zero]
      rw [hfree0, add_zero]
      unfold moundBaseMeasure at h1 ⊢
      rw [integral_map (measurable_mkVec3_const 0).aemeasurable h1.aestronglyMeasurable, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp [eZ, dotProduct, Fin.sum_univ_three]
    rw [hdiv, hgrad0, add_zero, hbdy] at hGGeZ
    linarith
  -- Step 2: Nonnegativity of z_cm and positivity of M_cap
  have hzcm_nn : 0 ≤ zcm := by
    apply div_nonneg _ hW.le
    refine integral_nonneg_of_ae ?_
    filter_upwards [hz_nn, hρg_nn] with x hx hρ
    exact mul_nonneg hx hρ
  have hIr2_nn : 0 ≤ Ir2 := by
    apply div_nonneg _ hW.le
    refine integral_nonneg_of_ae ?_
    filter_upwards [hρg_nn] with x hρ
    exact mul_nonneg (vec2NormSq_nonneg _) hρ
  have hIz2_pos' : 0 < Iz2 := div_pos hIz2_pos hW
  have hMcap_pos : 0 < Mcap := by
    dsimp [Mcap]
    have hKp := K_p_pos hφ
    exact lt_min (sq_pos_of_pos hRmax) (by positivity)
  -- Step 3: Both basal second-moment caps (geometric R_max² and constitutive I_{r²} + 2 K_p I_{z²})
  have hCap_geom : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W ≤ Rmax ^ 2 :=
    theorem_4_2_geom_cap hB_meas hW hdom (hBaseFric.mono fun _ h => h.1) hW_eq hInt_w hInt_r2w
  have hMC0 : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ 0 (σ x) := by
    filter_upwards [hMC] with x hx; simpa [InMohrCoulomb] using hx
  have hCap_mat : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W ≤ Ir2 + 2 * K_p φ * Iz2 := by
    have hbr := (theorem_4_2_sandpile_bracket hφ hW hB_meas hz_nn hMC0 hFree hGG
      hInt_z_div hInt_z_grad hInt_z_bdy hInt_z2_div hInt_z2_grad hInt_z2_bdy
      hInt_r2_div hInt_r2_grad hInt_r2_bdy hInt_zh_div hInt_zh_grad hInt_zh_bdy
      hInt_h_div hInt_h_grad hInt_h_bdy hInt_zσh hInt_xσz hInt_zσz hInt_z).2.1
    simp only [mul_zero, zero_mul, add_zero] at hbr
    exact hbr
  have hCap : (∫ p in B, vec2NormSq p * (-(t_n (mkVec3 p 0) 2))) / W ≤ Mcap :=
    le_min hCap_geom hCap_mat
  -- Step 4: Four virial identities + Cauchy--Schwarz base-friction bound
  have hSym : ∀ᵐ x ∂volume.restrict Ω, (σ x).IsHermitian := by
    filter_upwards [hMC] with x hx; exact hx.1
  have hIds := theorem_4_1_identities hB_meas hSym hFree hGG
    hInt_z_div hInt_z_grad hInt_z_bdy hInt_z2_div hInt_z2_grad hInt_z2_bdy
    hInt_r2_div hInt_r2_grad hInt_r2_bdy hInt_zh_div hInt_zh_grad hInt_zh_bdy
    hInt_h_div hInt_h_grad hInt_h_bdy hInt_zσh hInt_xσz
  have hW_ne : W ≠ 0 := hW.ne'
  have hId1 : (∫ x in Ω, σ x 2 2) = zcm * W := by
    rw [hIds.1]; dsimp [zcm]; field_simp [hW_ne]
  exact theorem_4_3_base_friction hφ hW hzcm_nn hMcap_pos hMC hId1 hIds.2.2.2 hW_eq hBaseFric hCap
    hInt_σh hInt_σz hInt_ptau hInt_w hInt_rw hInt_r2w

end GranularArching
