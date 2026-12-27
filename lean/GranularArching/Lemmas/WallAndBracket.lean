-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.MohrCoulomb

/-!
# Lemmas 4 and 5: 3D Wall Coulomb-Cone Corner Inequality & Rotation-Invariant Stress Bracket

Proves:
- **Lemma 4(1)** (`lemma_4_wall_cone_general`): 3D Coulomb wall-cone corner inequality
  `|σ_nz| ≤ (μ_w / √(h² - μ_w² t²)) (h σ_nn + t σ_nt)` whenever `h > μ_w |t|`.
- **Lemma 4(2)** (`lemma_4_wall_cone_mobilized`): under full downward slip `σ_nz = μ_w σ_nn`
  inside the 3D Coulomb cone, `σ_nt = 0` identically and `μ_w (h σ_nn + t σ_nt) ≤ H_sup σ_nz`.
- **Lemma 5** (`lemma_5_rot_bracket_3d`, `lemma_5_rot_bracket_2d`): rotation-invariant
  3D and 2D horizontal-to-vertical stress brackets for `σ ∈ C_MC(φ, c)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace GranularArching

/-! ## Lemma 4: 3D Wall Coulomb-Cone Corner Inequality -/

/-- **Lemma 4(1) (General 3D Wall Coulomb-Cone Corner Inequality).**
If `√(σ_nz² + σ_nt²) ≤ μ_w σ_nn`, `σ_nn ≥ 0`, `μ_w ≥ 0`, and `h > μ_w |t|`, then
`|σ_nz| ≤ (μ_w / √(h² - μ_w² t²)) * (h σ_nn + t σ_nt)`. -/
theorem lemma_4_wall_cone_general
    {h t μw σnn σnz σnt : ℝ}
    (hμw : 0 ≤ μw) (hσnn : 0 ≤ σnn)
    (hcone : Real.sqrt (σnz ^ 2 + σnt ^ 2) ≤ μw * σnn)
    (hcorner : μw * |t| < h) :
    |σnz| ≤ (μw / Real.sqrt (h ^ 2 - μw ^ 2 * t ^ 2)) * (h * σnn + t * σnt) := by
  have hpos : 0 < h := lt_of_le_of_lt (mul_nonneg hμw (abs_nonneg t)) hcorner
  have hrad_pos : 0 < h ^ 2 - μw ^ 2 * t ^ 2 := by
    have h1 : (μw * |t|) ^ 2 < h ^ 2 := by nlinarith [abs_nonneg t, mul_nonneg hμw (abs_nonneg t)]
    have h2 : (μw * |t|) ^ 2 = μw ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  set r := Real.sqrt (h ^ 2 - μw ^ 2 * t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_sq : r ^ 2 = h ^ 2 - μw ^ 2 * t ^ 2 := Real.sq_sqrt hrad_pos.le
  have hcone_sq : σnz ^ 2 + σnt ^ 2 ≤ (μw * σnn) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcone 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hkey : ∀ ε : ℝ, ε ^ 2 = 1 → ε * σnz * r - μw * t * σnt ≤ μw * h * σnn := by
    intro ε hε
    have hcs : (ε * σnz * r - μw * t * σnt) ^ 2 ≤ (r ^ 2 + (μw * t) ^ 2) * (σnz ^ 2 + σnt ^ 2) := by
      have hlag : (r ^ 2 + (μw * t) ^ 2) * (σnz ^ 2 + σnt ^ 2) -
          (ε * σnz * r - μw * t * σnt) ^ 2 = (ε * σnt * r + μw * t * σnz) ^ 2 := by
        rcases sq_eq_one_iff.mp hε with rfl | rfl <;> ring
      nlinarith [sq_nonneg (ε * σnt * r + μw * t * σnz)]
    have hsum_r : r ^ 2 + (μw * t) ^ 2 = h ^ 2 := by nlinarith [hr_sq]
    have hbd : (ε * σnz * r - μw * t * σnt) ^ 2 ≤ (μw * h * σnn) ^ 2 := by
      calc (ε * σnz * r - μw * t * σnt) ^ 2
          ≤ h ^ 2 * (σnz ^ 2 + σnt ^ 2) := by rwa [hsum_r] at hcs
        _ ≤ h ^ 2 * (μw * σnn) ^ 2 := mul_le_mul_of_nonneg_left hcone_sq (sq_nonneg h)
        _ = (μw * h * σnn) ^ 2 := by ring
    have hrhs_nn : 0 ≤ μw * h * σnn := by positivity
    nlinarith [sq_nonneg (ε * σnz * r - μw * t * σnt - μw * h * σnn)]
  have hplus := hkey 1 (by norm_num)
  have hminus := hkey (-1) (by norm_num)
  have habs : |σnz| * r ≤ μw * (h * σnn + t * σnt) := by
    rcases le_total 0 σnz with hge | hle
    · rw [abs_of_nonneg hge]; linarith
    · rw [abs_of_nonpos hle]; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
  linarith

/-- **Lemma 4(2) (Mobilized Downward Slip Equality).**
If `σ_nz = μ_w σ_nn` inside the 3D Coulomb wall cone `√(σ_nz² + σ_nt²) ≤ μ_w σ_nn` with
`σ_nn ≥ 0`, `μ_w ≥ 0`, then `σ_nt = 0` identically, and for every `H_sup > 0` with `h ≤ H_sup`,
`μ_w (h σ_nn + t σ_nt) = μ_w h σ_nn ≤ H_sup σ_nz`. -/
theorem lemma_4_wall_cone_mobilized
    {h t μw σnn σnz σnt Hsup : ℝ}
    (hμw : 0 ≤ μw) (hσnn : 0 ≤ σnn)
    (hcone : Real.sqrt (σnz ^ 2 + σnt ^ 2) ≤ μw * σnn)
    (hmob : σnz = μw * σnn) (hH : h ≤ Hsup) :
    σnt = 0 ∧
    μw * (h * σnn + t * σnt) = μw * h * σnn ∧
    μw * (h * σnn + t * σnt) ≤ Hsup * σnz := by
  have hcone_sq : σnz ^ 2 + σnt ^ 2 ≤ (μw * σnn) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcone 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hnt0 : σnt = 0 := by
    rw [hmob] at hcone_sq
    nlinarith [sq_nonneg σnt]
  refine ⟨hnt0, ?_, ?_⟩
  · rw [hnt0]; ring
  · rw [hnt0, hmob]
    have hprod : 0 ≤ μw * σnn := mul_nonneg hμw hσnn
    nlinarith

/-! ## Lemma 5: Rotation-Invariant Horizontal-to-Vertical Stress Bracket -/

/-- **Lemma 5 (2D / `(x, z)`-block Rotation-Invariant Stress Bracket).**
For every `σ ∈ C_MC(φ, c)` (`φ ∈ (0, π/2)`, `c ≥ 0`) and any two unit vectors `e₁, e₃`,
`K_a(φ) σ_zz - 2 c √K_a(φ) ≤ σ_xx ≤ K_p(φ) σ_zz + 2 c √K_p(φ)`. -/
theorem lemma_5_rot_bracket_2d
    {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : InMohrCoulomb φ c σ)
    {e₁ e₃ : Vec3} (he₁ : vec3NormSq e₁ = 1) (he₃ : vec3NormSq e₃ = 1) :
    K_a φ * normalStress σ e₃ - 2 * c * Real.sqrt (K_a φ) ≤ normalStress σ e₁ ∧
    normalStress σ e₁ ≤ K_p φ * normalStress σ e₃ + 2 * c * Real.sqrt (K_p φ) := by
  have hKp_pos := K_p_pos hφ
  have hKa_pos := K_a_pos hφ
  have hmul := K_p_mul_K_a hφ
  set a := c / Real.tan φ
  rcases hσ with ⟨hh, hnonneg, hratio⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hh.eigenvalues
  obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hh.eigenvalues
  set lam1 := Finset.univ.sup' Finset.univ_nonempty hh.eigenvalues
  set lam3 := Finset.univ.inf' Finset.univ_nonempty hh.eigenvalues
  have h1_le : normalStress (σ + a • (1 : Mat3)) e₁ ≤ lam1 :=
    normalStress_le_max_eig hh he₁ (fun i => Finset.le_sup' hh.eigenvalues (Finset.mem_univ i))
  have h1_ge : lam3 ≤ normalStress (σ + a • (1 : Mat3)) e₁ :=
    normalStress_ge_min_eig hh he₁ (fun i => Finset.inf'_le hh.eigenvalues (Finset.mem_univ i))
  have h3_le : normalStress (σ + a • (1 : Mat3)) e₃ ≤ lam1 :=
    normalStress_le_max_eig hh he₃ (fun i => Finset.le_sup' hh.eigenvalues (Finset.mem_univ i))
  have h3_ge : lam3 ≤ normalStress (σ + a • (1 : Mat3)) e₃ :=
    normalStress_ge_min_eig hh he₃ (fun i => Finset.inf'_le hh.eigenvalues (Finset.mem_univ i))
  have hlam_ratio : lam1 ≤ K_p φ * lam3 := by rw [hi₁, hi₃]; exact hratio i₁ i₃
  have hlam_Ka : K_a φ * lam1 ≤ lam3 := by
    calc K_a φ * lam1 ≤ K_a φ * (K_p φ * lam3) := mul_le_mul_of_nonneg_left hlam_ratio hKa_pos.le
      _ = (K_p φ * K_a φ) * lam3 := by ring
      _ = lam3 := by rw [hmul, one_mul]
  rw [normalStress_add_smul_one he₁] at h1_le h1_ge
  rw [normalStress_add_smul_one he₃] at h3_le h3_ge
  have hupper_tilde : normalStress σ e₁ + a ≤ K_p φ * (normalStress σ e₃ + a) := by
    calc normalStress σ e₁ + a ≤ lam1 := h1_le
      _ ≤ K_p φ * lam3 := hlam_ratio
      _ ≤ K_p φ * (normalStress σ e₃ + a) := mul_le_mul_of_nonneg_left h3_ge hKp_pos.le
  have hlower_tilde : K_a φ * (normalStress σ e₃ + a) ≤ normalStress σ e₁ + a := by
    calc K_a φ * (normalStress σ e₃ + a) ≤ K_a φ * lam1 := mul_le_mul_of_nonneg_left h3_le hKa_pos.le
      _ ≤ lam3 := hlam_Ka
      _ ≤ normalStress σ e₁ + a := h1_ge
  have hid_p : (K_p φ - 1) * a = 2 * c * Real.sqrt (K_p φ) := by
    dsimp [a]
    rw [show (K_p φ - 1) * (c / Real.tan φ) = c * ((K_p φ - 1) / Real.tan φ) by ring,
      K_p_sub_one_div_tan hφ]
    ring
  have hid_a : (1 - K_a φ) * a = 2 * c * Real.sqrt (K_a φ) := by
    dsimp [a]
    rw [show (1 - K_a φ) * (c / Real.tan φ) = c * ((1 - K_a φ) / Real.tan φ) by ring,
      one_sub_K_a_div_tan hφ]
    ring
  constructor <;> linarith

/-- **Lemma 5 (3D Rotation-Invariant Horizontal-to-Vertical Stress Bracket).**
For every `σ ∈ C_MC(φ, c)` (`φ ∈ (0, π/2)`, `c ≥ 0`) and every orthonormal frame `(e₁, e₂, e₃)`,
`2 K_a(φ) σ_zz - 4 c √K_a(φ) ≤ σ_xx + σ_yy ≤ 2 K_p(φ) σ_zz + 4 c √K_p(φ)`. -/
theorem lemma_5_rot_bracket_3d
    {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : InMohrCoulomb φ c σ)
    {e₁ e₂ e₃ : Vec3} (hframe : IsOrthonormalFrame3 e₁ e₂ e₃) :
    2 * K_a φ * normalStress σ e₃ - 4 * c * Real.sqrt (K_a φ) ≤
      normalStress σ e₁ + normalStress σ e₂ ∧
    normalStress σ e₁ + normalStress σ e₂ ≤
      2 * K_p φ * normalStress σ e₃ + 4 * c * Real.sqrt (K_p φ) := by
  have h1 := lemma_5_rot_bracket_2d hφ hσ hframe.1 hframe.2.2.1
  have h2 := lemma_5_rot_bracket_2d hφ hσ hframe.2.1 hframe.2.2.1
  exact ⟨by linarith, by linarith⟩

/-- Coordinate specialization of Lemma 5(1) to the standard basis `(eX, eY, eZ)`. -/
theorem lemma_5_standard_3d
    {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : InMohrCoulomb φ c σ) :
    2 * K_a φ * σ 2 2 - 4 * c * Real.sqrt (K_a φ) ≤ σ 0 0 + σ 1 1 ∧
    σ 0 0 + σ 1 1 ≤ 2 * K_p φ * σ 2 2 + 4 * c * Real.sqrt (K_p φ) := by
  have hframe : IsOrthonormalFrame3 eX eY eZ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [eX, eY, eZ, vec3NormSq, dotProduct, Fin.sum_univ_three]
  have h := lemma_5_rot_bracket_3d hφ hσ hframe
  have hx : normalStress σ eX = σ 0 0 := by
    simp [normalStress, eX, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hy : normalStress σ eY = σ 1 1 := by
    simp [normalStress, eY, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hz : normalStress σ eZ = σ 2 2 := by
    simp [normalStress, eZ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rwa [hx, hy, hz] at h

end GranularArching
