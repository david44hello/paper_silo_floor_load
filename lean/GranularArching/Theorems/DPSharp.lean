-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.DruckerPrager

/-!
# Sharpness of the Drucker--Prager bounds in Theorem 5B

The direct stress ratios strictly improve on the transferred Mohr--Coulomb bounds.
Two axisymmetric tensors attain the direct endpoints. The cone inclusion has a
different equality case, which persists under the hydrostatic shift for cohesion.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace GranularArching

private lemma dp_scale_properties {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3)) :
    let d := Real.sqrt 3 * a
    0 < d ∧ 2 * d < 1 ∧ d ^ 2 = 3 * a ^ 2 := by
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [(lt_div_iff₀ (by positivity)).mp ha']
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Both direct coefficients strictly improve on Lemma 5 at the transferred angle. -/
theorem theorem_5B_strict_bracket {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3)) :
    2 * K_a (phiDP a) < 2 * (1 - Real.sqrt 3 * a) / (1 + 2 * Real.sqrt 3 * a) ∧
    2 * (1 + Real.sqrt 3 * a) / (1 - 2 * Real.sqrt 3 * a) < 2 * K_p (phiDP a) := by
  rw [K_a, K_p, sin_phiDP ha ha', mul_assoc 2 (Real.sqrt 3) a]
  set d := Real.sqrt 3 * a
  obtain ⟨hd, hd', hd2⟩ : 0 < d ∧ 2 * d < 1 ∧ d ^ 2 = 3 * a ^ 2 := dp_scale_properties ha ha'
  have hden : 0 < 1 - 3 * a ^ 2 := by
    rw [← hd2]
    nlinarith only [hd', mul_lt_mul_of_pos_left hd' hd]
  -- The difference of the squares is (1 - 2d)².
  have hroot : Real.sqrt 3 * Real.sqrt (1 - 3 * a ^ 2) < 2 - d := by
    have hsq : (Real.sqrt 3 * Real.sqrt (1 - 3 * a ^ 2)) ^ 2 < (2 - d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hden.le, ← hd2]
      linarith only [sq_pos_of_pos (sub_pos.mpr hd')]
    nlinarith only [hsq, show 0 < 2 - d by linarith only [hd']]
  have hgap : 3 * d < sinPhiDP a * (2 - d) := by
    rw [sinPhiDP, div_mul_eq_mul_div, lt_div_iff₀ (Real.sqrt_pos.mpr hden)]
    dsimp only [d] at hroot ⊢
    linarith only [mul_lt_mul_of_pos_left hroot ha]
  obtain ⟨hs, hs'⟩ := sinPhiDP_mem_Ioo ha ha'
  constructor
  · rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hgap, mul_pos hs hd]
  · rw [← mul_div_assoc, div_lt_div_iff₀ (sub_pos.mpr hd') (sub_pos.mpr hs')]
    linarith only [hgap]

/-! ## Attainment of the two stress ratios -/

private lemma dp_axisymmetric_witness {a t : ℝ} (ha : 0 < a)
    (ht : t ^ 2 = 3 * a ^ 2) (ht' : 2 * t < 1) :
    let σ : Mat3 := diagonal ![1 + t, 1 + t, 1 - 2 * t]
    InDruckerPrager a 0 σ ∧ Real.sqrt (J2 σ) = a * I1 σ ∧
    0 < normalStress σ eZ ∧
    (normalStress σ eX + normalStress σ eY) / normalStress σ eZ =
      2 * (1 + t) / (1 - 2 * t) := by
  intro σ
  have hh : σ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [σ]
  have hI : I1 σ = 3 := by
    simp [σ, I1, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    ring
  have hJ : J2 σ = 3 * t ^ 2 := by
    unfold J2 devStress frobNormSq frobInner
    rw [hI]
    simp [σ, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
    ring
  have heq : Real.sqrt (J2 σ) = a * I1 σ := by
    rw [hJ, hI, ht, show 3 * (3 * a ^ 2) = (a * 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨⟨hh, by simp [heq], by simp [hI]⟩, heq, ?_, ?_⟩
  · simpa [σ, normalStress, eZ, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using
      sub_pos.mpr ht'
  · simp [σ, normalStress, eX, eY, eZ, dotProduct, Matrix.mulVec, Fin.sum_univ_three, two_mul]

/-- Explicit boundary tensors attaining the lower and upper ratios in
`theorem_5B_sharp_bracket`, both with strictly positive vertical stress. -/
theorem theorem_5B_bracket_witnesses {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3)) :
    let d := Real.sqrt 3 * a
    let σlo : Mat3 := diagonal ![1 - d, 1 - d, 1 + 2 * d]
    let σhi : Mat3 := diagonal ![1 + d, 1 + d, 1 - 2 * d]
    (InDruckerPrager a 0 σlo ∧ Real.sqrt (J2 σlo) = a * I1 σlo ∧
     0 < normalStress σlo eZ ∧
     (normalStress σlo eX + normalStress σlo eY) / normalStress σlo eZ =
       2 * (1 - d) / (1 + 2 * d)) ∧
    (InDruckerPrager a 0 σhi ∧ Real.sqrt (J2 σhi) = a * I1 σhi ∧
     0 < normalStress σhi eZ ∧
     (normalStress σhi eX + normalStress σhi eY) / normalStress σhi eZ =
       2 * (1 + d) / (1 - 2 * d)) := by
  intro d σlo σhi
  obtain ⟨hd, hd', hd2⟩ : 0 < d ∧ 2 * d < 1 ∧ d ^ 2 = 3 * a ^ 2 := dp_scale_properties ha ha'
  refine ⟨?_, dp_axisymmetric_witness ha hd2 hd'⟩
  simpa only [← sub_eq_add_neg, mul_neg, sub_neg_eq_add] using
    dp_axisymmetric_witness (t := -d) ha (by rw [neg_sq, hd2]) (by linarith only [hd])

private lemma dp_standard_frame : IsOrthonormalFrame3 eX eY eZ := by
  simp [IsOrthonormalFrame3, eX, eY, eZ, vec3NormSq, dotProduct, Fin.sum_univ_three]

/-- A pair of coefficients works for every cohesionless tensor and orthonormal
frame exactly when the proposed interval contains both direct endpoints. -/
theorem theorem_5B_bracket_optimal {a L U : ℝ} (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3)) :
    (∀ {σ : Mat3}, InDruckerPrager a 0 σ →
      ∀ {e₁ e₂ e₃ : Vec3}, IsOrthonormalFrame3 e₁ e₂ e₃ →
        L * normalStress σ e₃ ≤ normalStress σ e₁ + normalStress σ e₂ ∧
        normalStress σ e₁ + normalStress σ e₂ ≤ U * normalStress σ e₃) ↔
    L ≤ 2 * (1 - Real.sqrt 3 * a) / (1 + 2 * Real.sqrt 3 * a) ∧
    2 * (1 + Real.sqrt 3 * a) / (1 - 2 * Real.sqrt 3 * a) ≤ U := by
  constructor
  · intro h
    obtain ⟨⟨hlo, _, hzl, hel⟩, ⟨hhi, _, hzu, heu⟩⟩ := theorem_5B_bracket_witnesses ha ha'
    rw [mul_assoc 2 (Real.sqrt 3) a, ← hel, ← heu]
    exact ⟨(le_div_iff₀ hzl).mpr (h hlo dp_standard_frame).1,
      (div_le_iff₀ hzu).mpr (h hhi dp_standard_frame).2⟩
  · rintro ⟨hl, hu⟩ σ hσ e₁ e₂ e₃ hf
    obtain ⟨hh, hnn, _⟩ : InMohrCoulombZero (phiDP a) σ := by
      simpa [InMohrCoulomb, cDP] using theorem_5B_cone_inclusion ha ha' le_rfl hσ
    have hz : 0 ≤ normalStress σ e₃ := normalStress_ge_min_eig hh hf.2.2.1 hnn
    obtain ⟨hl', hu'⟩ := theorem_5B_sharp_bracket ha ha' hσ hf
    exact ⟨(mul_le_mul_of_nonneg_right hl hz).trans hl',
      hu'.trans (mul_le_mul_of_nonneg_right hu hz)⟩

/-! ## Simultaneous attainment for the translated cones -/

/-- Subtracting the hydrostatic shift from the cohesionless inclusion witness
gives equality in the Drucker--Prager yield condition and in the shifted
Mohr--Coulomb stress ratio for every nonnegative cohesion parameter. -/
theorem theorem_5B_sharp_witness_cohesive {a k : ℝ} (ha : 0 < a)
    (ha' : a < 1 / (2 * Real.sqrt 3)) (hk : 0 ≤ k) :
    let s := sinPhiDP a
    let σ₀ : Mat3 := diagonal ![1 + s, 1 + s ^ 2, 1 - s]
    let σ := σ₀ - (k / (3 * a)) • (1 : Mat3)
    let p := cDP a k / Real.tan (phiDP a)
    InDruckerPrager a k σ ∧ Real.sqrt (J2 σ) = a * I1 σ + k ∧
    InMohrCoulomb (phiDP a) (cDP a k) σ ∧ σ + p • (1 : Mat3) = σ₀ ∧
    0 < normalStress σ eZ + p ∧
    normalStress σ eX + p = K_p (phiDP a) * (normalStress σ eZ + p) := by
  intro s σ₀ σ p
  obtain ⟨h₀, hJ₀, hr₀⟩ := theorem_5B_sharp_witness ha ha'
  have hshift : σ + (k / (3 * a)) • (1 : Mat3) = σ₀ := sub_add_cancel _ _
  have hI : I1 σ + k / a = I1 σ₀ := by
    rw [← hshift, I1_add_smul_one]
    field_simp
  have hJ : Real.sqrt (J2 σ) = a * I1 σ + k := by
    have hdev : J2 σ = J2 σ₀ := by rw [← hshift, J2_add_smul_one]
    rw [hdev, hJ₀, ← hI, mul_add, mul_div_cancel₀ _ ha.ne']
  have hσ : InDruckerPrager a k σ := by
    refine ⟨?_, hJ.le, ?_⟩
    · simpa only [σ, σ₀, sub_eq_add_neg, neg_smul] using
        isHermitian_add_smul_one h₀.1 (-(k / (3 * a)))
    · rw [hI]
      simpa only [zero_div, add_zero] using h₀.2.2
  have hp : σ + p • (1 : Mat3) = σ₀ := by
    rw [show p = k / (3 * a) from cDP_div_tan_phiDP ha ha', hshift]
  refine ⟨hσ, hJ, theorem_5B_cone_inclusion ha ha' hk hσ, hp, ?_⟩
  rw [← normalStress_add_smul_one dp_standard_frame.1,
    ← normalStress_add_smul_one dp_standard_frame.2.2.1, hp]
  simpa [σ₀, s, normalStress, eX, eZ, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using
    And.intro (sub_pos.mpr (sinPhiDP_mem_Ioo ha ha').2) hr₀

end GranularArching
