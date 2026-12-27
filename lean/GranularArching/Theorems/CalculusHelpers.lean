-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Explicit Vector-Field Gradients and Elementary Integrals for S078

Computes `gradVec v x` and `frobInner (gradVec v x) σ` for every test vector field
used in Theorems 1–5, plus exact elementary integrals (`exp`, power laws).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching

/-! ## Elementary `fderiv` Helpers on `Vec3 = Fin 3 → ℝ` -/

lemma hasFDerivAt_coord (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
  hasFDerivAt_apply i x

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ 1 (fun y : Vec3 => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff

lemma measurable_mkVec3_const (z : ℝ) : Measurable (fun p : Vec2 => mkVec3 p z) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · simpa [mkVec3] using measurable_pi_apply (0 : Fin 2)
  · simpa [mkVec3] using measurable_pi_apply (1 : Fin 2)
  · simp [mkVec3]

lemma measurable_mkVec3_prod : Measurable (fun pz : Vec2 × ℝ => mkVec3 pz.1 pz.2) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · change Measurable (fun pz : Vec2 × ℝ => pz.1 0)
    exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
  · change Measurable (fun pz : Vec2 × ℝ => pz.1 1)
    exact (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
  · simpa [mkVec3] using measurable_snd

/-! ## 1. Constant Test Field `v(x) = c` (Theorems 1B, 3(3), 5A) -/

lemma gradVec_const (c x : Vec3) : gradVec (fun _ => c) x = 0 := by
  ext i j
  simp [gradVec]

lemma frobInner_zero_left (σ : Mat3) : frobInner 0 σ = 0 := by
  simp [frobInner]

/-! ## 2. Radial Test Field `v(x) = x - x₀` (Theorem 2B No-Self-Locking) -/

lemma gradVec_sub_const (x₀ x : Vec3) : gradVec (fun y => y - x₀) x = 1 := by
  ext i j
  unfold gradVec
  have hfn : (fun y : Vec3 => (y - x₀) i) = fun y => y i - x₀ i := rfl
  have hd : HasFDerivAt (fun y : Vec3 => (y - x₀) i)
      (ContinuousLinearMap.proj (R := ℝ) i) x := by
    simpa [hfn] using (hasFDerivAt_coord i x).sub_const (x₀ i)
  rw [hd.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

lemma frobInner_one_left (σ : Mat3) : frobInner 1 σ = σ.trace := by
  simp [frobInner, Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_three]

lemma contDiffOn_sub_const (x₀ : Vec3) (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => y - x₀) U :=
  (contDiff_id.sub contDiff_const).contDiffOn

/-! ## 3. Exponential Vertical & Horizontal Test Fields (Theorems 1A, 2A, 2B) -/

lemma contDiffOn_exp_eZ (α : ℝ) (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => Real.exp (α * y 2) • eZ) U := by
  have h1 : ContDiff ℝ 1 (fun y : Vec3 => Real.exp (α * y 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 2))
  exact (h1.smul contDiff_const).contDiffOn

lemma frobInner_gradVec_exp_eZ (α : ℝ) (x : Vec3) (σ : Mat3) :
    frobInner (gradVec (fun y => Real.exp (α * y 2) • eZ) x) σ =
      α * Real.exp (α * x 2) * σ 2 2 := by
  have hd0 : (fun y : Vec3 => (Real.exp (α * y 2) • eZ) 0) = fun _ => 0 := by ext y; simp [eZ]
  have hd1 : (fun y : Vec3 => (Real.exp (α * y 2) • eZ) 1) = fun _ => 0 := by ext y; simp [eZ]
  have hd2 : HasFDerivAt (fun y : Vec3 => (Real.exp (α * y 2) • eZ) 2)
      ((α * Real.exp (α * x 2)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => (Real.exp (α * y 2) • eZ) 2) = fun y => Real.exp (α * y 2) := by
      ext y; simp [eZ]
    rw [hfn]
    have h1 : HasFDerivAt (fun y : Vec3 => α * y 2)
        (α • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
      simpa using (hasFDerivAt_coord 2 x).const_mul α
    convert h1.exp using 1
    ext v; simp; ring
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0, hd1, hd2.fderiv]
  simp

lemma contDiff_horizVec3 : ContDiff ℝ 1 (fun y : Vec3 => horizVec3 (horiz y)) := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · simpa [horizVec3, horiz] using contDiff_coord 0
  · simpa [horizVec3, horiz] using contDiff_coord 1
  · simpa [horizVec3, horiz] using (contDiff_const : ContDiff ℝ 1 (fun _ : Vec3 => (0 : ℝ)))

lemma contDiffOn_exp_horiz (c α : ℝ) (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => (c * Real.exp (α * y 2)) • horizVec3 (horiz y)) U := by
  have h1 : ContDiff ℝ 1 (fun y : Vec3 => c * Real.exp (α * y 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 2)))
  exact (h1.smul contDiff_horizVec3).contDiffOn

lemma frobInner_gradVec_exp_horiz (c α : ℝ) (x : Vec3) (σ : Mat3) :
    frobInner (gradVec (fun y => (c * Real.exp (α * y 2)) • horizVec3 (horiz y)) x) σ =
      c * Real.exp (α * x 2) * (σ 0 0 + σ 1 1 + α * dotProduct (horiz x) (horizShear σ)) := by
  have hE : HasFDerivAt (fun y : Vec3 => c * Real.exp (α * y 2))
      ((c * Real.exp (α * x 2) * α) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have h1 : HasFDerivAt (fun y : Vec3 => α * y 2)
        (α • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
      simpa using (hasFDerivAt_coord 2 x).const_mul α
    convert h1.exp.const_mul c using 1
    ext v; simp; ring
  have hd0 : HasFDerivAt (fun y : Vec3 => ((c * Real.exp (α * y 2)) • horizVec3 (horiz y)) 0)
      ((c * Real.exp (α * x 2)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        (x 0 * (c * Real.exp (α * x 2) * α)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => ((c * Real.exp (α * y 2)) • horizVec3 (horiz y)) 0) =
        fun y => (c * Real.exp (α * y 2)) * y 0 := by ext y; simp [horizVec3, horiz]
    rw [hfn]
    convert hE.mul (hasFDerivAt_coord 0 x) using 1
    ext v; simp; ring
  have hd1 : HasFDerivAt (fun y : Vec3 => ((c * Real.exp (α * y 2)) • horizVec3 (horiz y)) 1)
      ((c * Real.exp (α * x 2)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        (x 1 * (c * Real.exp (α * x 2) * α)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => ((c * Real.exp (α * y 2)) • horizVec3 (horiz y)) 1) =
        fun y => (c * Real.exp (α * y 2)) * y 1 := by ext y; simp [horizVec3, horiz]
    rw [hfn]
    convert hE.mul (hasFDerivAt_coord 1 x) using 1
    ext v; simp; ring
  have hd2 : (fun y : Vec3 => ((c * Real.exp (α * y 2)) • horizVec3 (horiz y)) 2) = fun _ => 0 := by
    ext y; simp [horizVec3, horiz]
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0.fderiv, hd1.fderiv, hd2]
  simp [dotProduct, horiz, horizShear, Fin.sum_univ_two]
  ring

/-! ## 4. Sandpile Test Fields (Theorem 4) -/

lemma contDiffOn_z_eZ (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => y 2 • eZ) U :=
  ((contDiff_coord 2).smul contDiff_const).contDiffOn

lemma frobInner_gradVec_z_eZ (x : Vec3) (σ : Mat3) :
    frobInner (gradVec (fun y => y 2 • eZ) x) σ = σ 2 2 := by
  have hd0 : (fun y : Vec3 => (y 2 • eZ) 0) = fun _ => 0 := by ext y; simp [eZ]
  have hd1 : (fun y : Vec3 => (y 2 • eZ) 1) = fun _ => 0 := by ext y; simp [eZ]
  have hd2 : (fun y : Vec3 => (y 2 • eZ) 2) = fun y => y 2 := by ext y; simp [eZ]
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0, hd1, hd2, (hasFDerivAt_coord 2 x).fderiv]
  simp

lemma contDiffOn_half_zSq_eZ (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) U :=
  ((contDiff_const.mul ((contDiff_coord 2).pow 2)).smul contDiff_const).contDiffOn

lemma frobInner_gradVec_half_zSq_eZ (x : Vec3) (σ : Mat3) :
    frobInner (gradVec (fun y => ((1 / 2 : ℝ) * y 2 ^ 2) • eZ) x) σ = x 2 * σ 2 2 := by
  have hd0 : (fun y : Vec3 => (((1 / 2 : ℝ) * y 2 ^ 2) • eZ) 0) = fun _ => 0 := by ext y; simp [eZ]
  have hd1 : (fun y : Vec3 => (((1 / 2 : ℝ) * y 2 ^ 2) • eZ) 1) = fun _ => 0 := by ext y; simp [eZ]
  have hd2 : HasFDerivAt (fun y : Vec3 => (((1 / 2 : ℝ) * y 2 ^ 2) • eZ) 2)
      (x 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => (((1 / 2 : ℝ) * y 2 ^ 2) • eZ) 2) =
        fun y => (1 / 2 : ℝ) * (y 2 * y 2) := by ext y; simp [eZ, sq]
    rw [hfn]
    convert ((hasFDerivAt_coord 2 x).mul (hasFDerivAt_coord 2 x)).const_mul (1 / 2 : ℝ) using 1
    ext v; simp; ring
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0, hd1, hd2.fderiv]
  simp

lemma contDiffOn_half_rSq_eZ (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) U := by
  have hr : ContDiff ℝ 1 (fun y : Vec3 => vec2NormSq (horiz y)) := by
    have hfn : (fun y : Vec3 => vec2NormSq (horiz y)) = fun y => y 0 * y 0 + y 1 * y 1 := by
      ext y; simp [vec2NormSq, dotProduct, horiz, Fin.sum_univ_two]
    rw [hfn]
    exact ((contDiff_coord 0).mul (contDiff_coord 0)).add
      ((contDiff_coord 1).mul (contDiff_coord 1))
  exact ((contDiff_const.mul hr).smul contDiff_const).contDiffOn

lemma frobInner_gradVec_half_rSq_eZ (x : Vec3) {σ : Mat3} (hσ : σ.IsHermitian) :
    frobInner (gradVec (fun y => ((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) x) σ =
      dotProduct (horiz x) (horizShear σ) := by
  have hsym02 : σ 2 0 = σ 0 2 := by
    have := congr_fun (congr_fun hσ.eq 0) 2; simpa using this
  have hsym12 : σ 2 1 = σ 1 2 := by
    have := congr_fun (congr_fun hσ.eq 1) 2; simpa using this
  have hd0 : (fun y : Vec3 => (((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) 0) = fun _ => 0 := by
    ext y; simp [eZ]
  have hd1 : (fun y : Vec3 => (((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) 1) = fun _ => 0 := by
    ext y; simp [eZ]
  have hd2 : HasFDerivAt (fun y : Vec3 => (((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) 2)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
       x 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => (((1 / 2 : ℝ) * vec2NormSq (horiz y)) • eZ) 2) =
        fun y => (1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1) := by
      ext y; simp [eZ, vec2NormSq, dotProduct, horiz, Fin.sum_univ_two]
    rw [hfn]
    convert (((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 0 x)).add
      ((hasFDerivAt_coord 1 x).mul (hasFDerivAt_coord 1 x))).const_mul (1 / 2 : ℝ) using 1
    ext v; simp; ring
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0, hd1, hd2.fderiv]
  simp [dotProduct, horiz, horizShear, Fin.sum_univ_two, hsym02, hsym12]

lemma contDiffOn_z_horiz (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => y 2 • horizVec3 (horiz y)) U :=
  ((contDiff_coord 2).smul contDiff_horizVec3).contDiffOn

lemma frobInner_gradVec_z_horiz (x : Vec3) (σ : Mat3) :
    frobInner (gradVec (fun y => y 2 • horizVec3 (horiz y)) x) σ =
      x 2 * (σ 0 0 + σ 1 1) + dotProduct (horiz x) (horizShear σ) := by
  have hd0 : HasFDerivAt (fun y : Vec3 => (y 2 • horizVec3 (horiz y)) 0)
      (x 2 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
       x 0 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => (y 2 • horizVec3 (horiz y)) 0) = fun y => y 2 * y 0 := by
      ext y; simp [horizVec3, horiz]
    rw [hfn]
    convert (hasFDerivAt_coord 2 x).mul (hasFDerivAt_coord 0 x) using 1
  have hd1 : HasFDerivAt (fun y : Vec3 => (y 2 • horizVec3 (horiz y)) 1)
      (x 2 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
       x 1 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x := by
    have hfn : (fun y : Vec3 => (y 2 • horizVec3 (horiz y)) 1) = fun y => y 2 * y 1 := by
      ext y; simp [horizVec3, horiz]
    rw [hfn]
    convert (hasFDerivAt_coord 2 x).mul (hasFDerivAt_coord 1 x) using 1
  have hd2 : (fun y : Vec3 => (y 2 • horizVec3 (horiz y)) 2) = fun _ => 0 := by
    ext y; simp [horizVec3, horiz]
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0.fderiv, hd1.fderiv, hd2]
  simp [dotProduct, horiz, horizShear, Fin.sum_univ_two]
  ring

lemma contDiffOn_horiz (U : Set Vec3) :
    ContDiffOn ℝ 1 (fun y : Vec3 => horizVec3 (horiz y)) U :=
  contDiff_horizVec3.contDiffOn

lemma frobInner_gradVec_horiz (x : Vec3) (σ : Mat3) :
    frobInner (gradVec (fun y => horizVec3 (horiz y)) x) σ = σ 0 0 + σ 1 1 := by
  have hd0 : (fun y : Vec3 => (horizVec3 (horiz y)) 0) = fun y => y 0 := by
    ext y; simp [horizVec3, horiz]
  have hd1 : (fun y : Vec3 => (horizVec3 (horiz y)) 1) = fun y => y 1 := by
    ext y; simp [horizVec3, horiz]
  have hd2 : (fun y : Vec3 => (horizVec3 (horiz y)) 2) = fun _ => 0 := by
    ext y; simp [horizVec3, horiz]
  unfold frobInner gradVec
  simp only [Fin.sum_univ_three]
  rw [hd0, hd1, hd2, (hasFDerivAt_coord 0 x).fderiv, (hasFDerivAt_coord 1 x).fderiv]
  simp

/-! ## 5. Elementary Integrals: Exponentials and Power Laws -/

lemma integral_exp_Ioo (α H : ℝ) (hH : 0 ≤ H) :
    ∫ z in Ioo (0 : ℝ) H, Real.exp (α * z) = expQuotPos α H := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH]
  unfold expQuotPos
  by_cases hα : α = 0
  · subst hα; simp
  · rw [ite_eq_right_iff.mpr (fun h => (hα h).elim)]
    have hd : ∀ z ∈ uIcc (0 : ℝ) H,
        HasDerivAt (fun t => Real.exp (α * t) / α) (Real.exp (α * z)) z := fun z _ => by
      have h1 : HasDerivAt (fun t => α * t) α z := by
        simpa using (hasDerivAt_id z).const_mul α
      have h2 := h1.exp.div_const α
      convert h2 using 1
      field_simp [hα]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _ _)]
    simp [sub_div]

lemma integral_exp_neg_Ioo (α H : ℝ) (hH : 0 ≤ H) :
    ∫ z in Ioo (0 : ℝ) H, Real.exp (-α * z) = expQuot α H := by
  rw [integral_exp_Ioo (-α) H hH]
  unfold expQuotPos expQuot
  by_cases hα : α = 0
  · simp [hα]
  · have hneg : -α ≠ 0 := neg_ne_zero.mpr hα
    rw [ite_eq_right_iff.mpr (fun h => (hneg h).elim), ite_eq_right_iff.mpr (fun h => (hα h).elim)]
    field_simp [hα]
    ring

lemma integral_rpow_hopper {s1 s0 m : ℝ} (hs1 : 0 < s1) (hs : s1 < s0) :
    ∫ s in Ioo s1 s0, s ^ (2 - m) = s1 ^ (3 - m) * Phi_m m (s1 / s0) := by
  have hs0 : 0 < s0 := lt_trans hs1 hs
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  unfold Phi_m
  by_cases hm : m = 3
  · subst hm
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    have hpow : (fun s : ℝ => s ^ ((2 : ℝ) - 3)) = fun s => s⁻¹ := by
      ext s; rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow, show (3 : ℝ) - 3 = 0 by norm_num, Real.rpow_zero, one_mul]
    rw [integral_inv_of_pos hs1 hs0, one_div, Real.log_inv, Real.log_div hs1.ne' hs0.ne',
      Real.log_div hs0.ne' hs1.ne']
    ring
  · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim)]
    have hne : (2 : ℝ) - m ≠ -1 := by intro h; apply hm; linarith
    have hmem : (0 : ℝ) ∉ uIcc s1 s0 := by
      rw [uIcc_of_le hs.le]; rintro ⟨h1, _⟩; linarith
    rw [integral_rpow (Or.inr ⟨hne, hmem⟩)]
    have h3 : (2 : ℝ) - m + 1 = 3 - m := by ring
    rw [h3]
    have hsub : m - 3 ≠ 0 := sub_ne_zero.mpr hm
    have h3m : (3 : ℝ) - m = -(m - 3) := by ring
    have hu : (s1 / s0) ^ (m - 3) = s0 ^ (3 - m) / s1 ^ (3 - m) := by
      rw [Real.div_rpow hs1.le hs0.le, h3m, Real.rpow_neg hs0.le, Real.rpow_neg hs1.le]
      field_simp [(Real.rpow_pos_of_pos hs1 _).ne', (Real.rpow_pos_of_pos hs0 _).ne']
    rw [hu]
    have hp1 : s1 ^ (3 - m) ≠ 0 := (Real.rpow_pos_of_pos hs1 _).ne'
    field_simp [hsub, hp1]
    ring

end GranularArching
