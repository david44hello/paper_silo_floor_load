-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Foundational Algebraic Lemmas on the 3D Mohr--Coulomb Cone (Lemma 1 & Cone Properties)

Proves:
- Exact trigonometric identities for `K_p(φ)`, `K_a(φ)`, and `tan φ` on `(0, π/2)`.
- Spectral representation of `normalStress` and `shearTraction` for symmetric `3 × 3` matrices.
- **Lemma 1** (`lemma_1_mc_equiv_zero`, `lemma_1_mc_equiv`): exact equivalence between the
  eigenvalue ratio condition `σ ∈ C_MC(φ, c)` and the plane-traction inequality
  `σ_nn ≥ -c cot φ` and `|τ_n| ≤ σ_nn tan φ + c` for every unit normal `n ∈ S²`.
- Cone trace-to-normal bound (`mc_trace_le_mul_normalStress`) and trace-zero vanishing
  (`mc_eq_zero_of_trace_eq_zero`), used in Theorem 2B (no self-locking).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace GranularArching

/-! ## Basic Trigonometric & Rankine Coefficient Identities -/

lemma sin_pos_of_mem_Ioo {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [Real.pi_pos])

lemma cos_pos_of_mem_Ioo {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ.2⟩

lemma sin_lt_one_of_mem_Ioo {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : Real.sin φ < 1 := by
  have hc := cos_pos_of_mem_Ioo hφ
  have hsq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith

lemma tan_pos_of_mem_Ioo {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 0 < Real.tan φ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pos_of_mem_Ioo hφ) (cos_pos_of_mem_Ioo hφ)

lemma K_p_pos {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 0 < K_p φ := by
  unfold K_p
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  exact div_pos (by linarith) (by linarith)

lemma K_p_gt_one {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 1 < K_p φ := by
  unfold K_p
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  rw [one_lt_div (by linarith)]
  linarith

lemma K_a_pos {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 0 < K_a φ := by
  unfold K_a
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  exact div_pos (by linarith) (by linarith)

lemma K_a_lt_one {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : K_a φ < 1 := by
  unfold K_a
  have hs := sin_pos_of_mem_Ioo hφ
  rw [div_lt_one (by linarith)]
  linarith

lemma K_p_mul_K_a {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : K_p φ * K_a φ = 1 := by
  unfold K_p K_a
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  field_simp [show (1 : ℝ) - Real.sin φ ≠ 0 by linarith, show (1 : ℝ) + Real.sin φ ≠ 0 by linarith]

lemma K_p_sub_one_div_add_one {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (K_p φ - 1) / (K_p φ + 1) = Real.sin φ := by
  unfold K_p
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have h1 : (1 : ℝ) - Real.sin φ ≠ 0 := by linarith
  field_simp [h1]
  ring

lemma three_K_p_add_one_div {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (3 * K_p φ + 1) / (2 * (K_p φ + 1)) = 1 + Real.sin φ / 2 := by
  unfold K_p
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have h1 : (1 : ℝ) - Real.sin φ ≠ 0 := by linarith
  field_simp [h1]
  ring

lemma K_p_add_three_div {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (K_p φ + 3) / (2 * (K_p φ + 1)) = 1 - Real.sin φ / 2 := by
  unfold K_p
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have h1 : (1 : ℝ) - Real.sin φ ≠ 0 := by linarith
  field_simp [h1]
  ring

lemma K_p_sub_one_div_tan {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (K_p φ - 1) / Real.tan φ = 2 * Real.sqrt (K_p φ) := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hsq : Real.cos φ ^ 2 = (1 - Real.sin φ) * (1 + Real.sin φ) := by
    have := Real.sin_sq_add_cos_sq φ; linarith
  have hcos_eq : Real.cos φ = Real.sqrt ((1 - Real.sin φ) * (1 + Real.sin φ)) := by
    rw [← hsq, Real.sqrt_sq hc.le]
  have hKp : Real.sqrt (K_p φ) = Real.cos φ / (1 - Real.sin φ) := by
    unfold K_p
    rw [Real.sqrt_div (by linarith), show Real.cos φ / (1 - Real.sin φ) =
      Real.sqrt ((1 + Real.sin φ) * (1 - Real.sin φ)) / (1 - Real.sin φ) by
        rw [mul_comm, ← hcos_eq]]
    rw [Real.sqrt_mul (by linarith)]
    have hpos : 0 < Real.sqrt (1 - Real.sin φ) := Real.sqrt_pos.mpr (by linarith)
    have hsq2 : Real.sqrt (1 - Real.sin φ) * Real.sqrt (1 - Real.sin φ) = 1 - Real.sin φ :=
      Real.mul_self_sqrt (by linarith)
    field_simp [hpos.ne', show (1 : ℝ) - Real.sin φ ≠ 0 by linarith]
    nlinarith [hsq2]
  rw [hKp, Real.tan_eq_sin_div_cos, K_p]
  field_simp [hs.ne', hc.ne', show (1 : ℝ) - Real.sin φ ≠ 0 by linarith]
  ring

lemma one_sub_K_a_div_tan {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (1 - K_a φ) / Real.tan φ = 2 * Real.sqrt (K_a φ) := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hsq : Real.cos φ ^ 2 = (1 - Real.sin φ) * (1 + Real.sin φ) := by
    have := Real.sin_sq_add_cos_sq φ; linarith
  have hcos_eq : Real.cos φ = Real.sqrt ((1 - Real.sin φ) * (1 + Real.sin φ)) := by
    rw [← hsq, Real.sqrt_sq hc.le]
  have hKa : Real.sqrt (K_a φ) = Real.cos φ / (1 + Real.sin φ) := by
    unfold K_a
    rw [Real.sqrt_div (by linarith), hcos_eq, Real.sqrt_mul (by linarith)]
    have hpos : 0 < Real.sqrt (1 + Real.sin φ) := Real.sqrt_pos.mpr (by linarith)
    have hsq2 : Real.sqrt (1 + Real.sin φ) * Real.sqrt (1 + Real.sin φ) = 1 + Real.sin φ :=
      Real.mul_self_sqrt (by linarith)
    field_simp [hpos.ne', show (1 : ℝ) + Real.sin φ ≠ 0 by linarith]
    nlinarith [hsq2]
  rw [hKa, Real.tan_eq_sin_div_cos, K_a]
  field_simp [hs.ne', hc.ne', show (1 : ℝ) + Real.sin φ ≠ 0 by linarith]
  ring

/-! ## Spectral Representation of Normal Stress and Shear Traction -/

lemma vec3NormSq_nonneg (v : Vec3) : 0 ≤ vec3NormSq v := by
  unfold vec3NormSq dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma vec2NormSq_nonneg (v : Vec2) : 0 ≤ vec2NormSq v := by
  unfold vec2NormSq dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma vec3Norm_nonneg (v : Vec3) : 0 ≤ vec3Norm v := Real.sqrt_nonneg _

lemma vec3Norm_sq (v : Vec3) : vec3Norm v ^ 2 = vec3NormSq v :=
  Real.sq_sqrt (vec3NormSq_nonneg v)

lemma vec3NormSq_shearTraction {σ : Mat3} {n : Vec3} (hn : vec3NormSq n = 1) :
    vec3NormSq (shearTraction σ n) = vec3NormSq (σ.mulVec n) - (normalStress σ n) ^ 2 := by
  unfold vec3NormSq shearTraction normalStress
  simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (σ.mulVec n) n]
  have hn' : dotProduct n n = 1 := hn
  rw [hn']
  ring

lemma real_unitary_transpose_mul_self {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    (U : Mat3)ᵀ * (U : Mat3) = 1 := by
  have h := Unitary.coe_star_mul_self U
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma real_unitary_mul_transpose_self {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    (U : Mat3) * (U : Mat3)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self U
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma real_spectral_eq {σ : Mat3} (hσ : σ.IsHermitian) :
    σ = (hσ.eigenvectorUnitary : Mat3) * Matrix.diagonal hσ.eigenvalues *
      (hσ.eigenvectorUnitary : Mat3)ᵀ := by
  have h := hσ.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

lemma spectral_weights_sum {σ : Mat3} (hσ : σ.IsHermitian) (n : Vec3) :
    ∑ i : Fin 3, ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 = vec3NormSq n := by
  set U : Mat3 := (hσ.eigenvectorUnitary : Mat3)
  set w : Vec3 := Uᵀ.mulVec n
  have hdot : dotProduct w w = dotProduct n n := by
    calc dotProduct (Uᵀ.mulVec n) (Uᵀ.mulVec n)
        = dotProduct n (U.mulVec (Uᵀ.mulVec n)) := by
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      _ = dotProduct n ((U * Uᵀ).mulVec n) := by rw [mulVec_mulVec]
      _ = dotProduct n n := by rw [real_unitary_mul_transpose_self, one_mulVec]
  simpa [vec3NormSq, dotProduct, sq] using hdot

lemma spectral_normalStress {σ : Mat3} (hσ : σ.IsHermitian) (n : Vec3) :
    normalStress σ n =
      ∑ i : Fin 3, hσ.eigenvalues i * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 := by
  set U : Mat3 := (hσ.eigenvectorUnitary : Mat3)
  set w : Vec3 := Uᵀ.mulVec n
  have hspec := real_spectral_eq hσ
  unfold normalStress
  conv_lhs => rw [hspec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h1 : n ᵥ* U = Uᵀ.mulVec n := by rw [← mulVec_transpose]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, w, sq]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma spectral_mulVec_normSq {σ : Mat3} (hσ : σ.IsHermitian) (n : Vec3) :
    vec3NormSq (σ.mulVec n) =
      ∑ i : Fin 3, (hσ.eigenvalues i) ^ 2 * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 := by
  set U : Mat3 := (hσ.eigenvectorUnitary : Mat3)
  set w : Vec3 := Uᵀ.mulVec n
  have hspec := real_spectral_eq hσ
  unfold vec3NormSq
  conv_lhs => rw [hspec]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set v : Vec3 := (Matrix.diagonal hσ.eigenvalues).mulVec w
  have hdot : dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
    calc dotProduct (U.mulVec v) (U.mulVec v)
        = dotProduct v (Uᵀ.mulVec (U.mulVec v)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = dotProduct v ((Uᵀ * U).mulVec v) := by rw [← mulVec_mulVec]
      _ = dotProduct v v := by rw [real_unitary_transpose_mul_self, one_mulVec]
  rw [hdot]
  simp only [dotProduct, v, Matrix.mulVec_diagonal, sq]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma eigenvector_unit {σ : Mat3} (hσ : σ.IsHermitian) (i : Fin 3) :
    vec3NormSq (⇑(hσ.eigenvectorBasis i)) = 1 := by
  have h := hσ.eigenvectorBasis.orthonormal.1 i
  have h2 : ‖hσ.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [vec3NormSq, dotProduct, sq, Real.norm_eq_abs] using h2

lemma eigenvector_orthog {σ : Mat3} (hσ : σ.IsHermitian) {i j : Fin 3} (hij : i ≠ j) :
    dotProduct (⇑(hσ.eigenvectorBasis i)) (⇑(hσ.eigenvectorBasis j)) = 0 := by
  have h := hσ.eigenvectorBasis.orthonormal.2 hij
  dsimp only at h
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

lemma normalStress_eigenvector {σ : Mat3} (hσ : σ.IsHermitian) (i : Fin 3) :
    normalStress σ (⇑(hσ.eigenvectorBasis i)) = hσ.eigenvalues i := by
  unfold normalStress
  rw [hσ.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
  have hu : dotProduct (⇑(hσ.eigenvectorBasis i)) (⇑(hσ.eigenvectorBasis i)) = 1 :=
    eigenvector_unit hσ i
  rw [hu, mul_one]

lemma normalStress_ge_min_eig {σ : Mat3} (hσ : σ.IsHermitian) {n : Vec3}
    (hn : vec3NormSq n = 1) {m : ℝ} (hm : ∀ i : Fin 3, m ≤ hσ.eigenvalues i) :
    m ≤ normalStress σ n := by
  rw [spectral_normalStress hσ n]
  have hsum := spectral_weights_sum hσ n
  rw [hn] at hsum
  calc m = m * 1 := (mul_one m).symm
    _ = m * ∑ i : Fin 3, ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 := by rw [hsum]
    _ = ∑ i : Fin 3, m * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin 3, hσ.eigenvalues i * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _))

lemma normalStress_le_max_eig {σ : Mat3} (hσ : σ.IsHermitian) {n : Vec3}
    (hn : vec3NormSq n = 1) {M : ℝ} (hM : ∀ i : Fin 3, hσ.eigenvalues i ≤ M) :
    normalStress σ n ≤ M := by
  rw [spectral_normalStress hσ n]
  have hsum := spectral_weights_sum hσ n
  rw [hn] at hsum
  calc ∑ i : Fin 3, hσ.eigenvalues i * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2
      ≤ ∑ i : Fin 3, M * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _))
    _ = M * ∑ i : Fin 3, ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = M := by rw [hsum, mul_one]

private lemma mc_shear_bound_aux {lam1 lam3 s q φ : ℝ}
    (hs : 0 < Real.sin φ) (hs1 : Real.sin φ < 1) (hc : 0 < Real.cos φ)
    (hlam3 : 0 < lam3) (hlam1 : lam3 ≤ lam1) (hlam_ratio : lam1 ≤ K_p φ * lam3)
    (hquad : q ≤ (lam1 + lam3) * s - lam1 * lam3) :
    q - s ^ 2 ≤ (s * Real.tan φ) ^ 2 := by
  have h1 : lam1 * (1 - Real.sin φ) ≤ (1 + Real.sin φ) * lam3 := by
    have h := hlam_ratio
    unfold K_p at h
    rw [div_mul_eq_mul_div] at h
    exact (le_div_iff₀ (by linarith)).mp h
  have hsin_bound : (lam1 - lam3) ^ 2 ≤ Real.sin φ ^ 2 * (lam1 + lam3) ^ 2 := by
    have h2 : lam1 - lam3 ≤ Real.sin φ * (lam1 + lam3) := by linarith
    have h3 : 0 ≤ lam1 - lam3 := by linarith
    nlinarith
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hkey : Real.cos φ ^ 2 * (lam1 + lam3) ^ 2 ≤ 4 * lam1 * lam3 := by
    rw [hcsq]; nlinarith [hsin_bound]
  have hmain : Real.cos φ ^ 2 * ((lam1 + lam3) * s - lam1 * lam3) ≤ s ^ 2 := by
    have h4 : 0 < 4 * lam1 * lam3 := by nlinarith
    have hcomp : 4 * lam1 * lam3 * ((lam1 + lam3) * s - lam1 * lam3) ≤ (lam1 + lam3) ^ 2 * s ^ 2 := by
      nlinarith [sq_nonneg ((lam1 + lam3) * s - 2 * lam1 * lam3)]
    have hmul1 : 4 * lam1 * lam3 * (Real.cos φ ^ 2 * ((lam1 + lam3) * s - lam1 * lam3)) ≤
        Real.cos φ ^ 2 * (lam1 + lam3) ^ 2 * s ^ 2 := by nlinarith
    have hmul2 : Real.cos φ ^ 2 * (lam1 + lam3) ^ 2 * s ^ 2 ≤ 4 * lam1 * lam3 * s ^ 2 := by
      nlinarith [sq_nonneg s]
    nlinarith
  have hcos2 : 0 < Real.cos φ ^ 2 := sq_pos_of_pos hc
  have h2 : Real.cos φ ^ 2 * q ≤ s ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hquad hcos2.le) hmain
  have hdiff : (q - s ^ 2) * Real.cos φ ^ 2 ≤ s ^ 2 * Real.sin φ ^ 2 := by nlinarith [hcsq]
  rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow, mul_div_assoc']
  exact (le_div_iff₀ hcos2).mpr hdiff

private lemma mc_ratio_of_tan_aux {x y φ : ℝ}
    (hs : 0 < Real.sin φ) (hs1 : Real.sin φ < 1) (hc : 0 < Real.cos φ)
    (hx : 0 < x) (hy : 0 < y) (hyx : y < x)
    (h : (y / (x + y)) * (x / (x + y)) * (x - y) ^ 2 ≤
      ((y / (x + y)) * x + (x / (x + y)) * y) ^ 2 * Real.tan φ ^ 2) :
    x ≤ K_p φ * y := by
  have hsum : 0 < x + y := by linarith
  have hsum2 : 0 < (x + y) ^ 2 := sq_pos_of_pos hsum
  have hlhs : (y / (x + y)) * (x / (x + y)) * (x - y) ^ 2 =
      x * y * (x - y) ^ 2 / (x + y) ^ 2 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div]; congr 1 <;> ring
  have hrhs : ((y / (x + y)) * x + (x / (x + y)) * y) ^ 2 * Real.tan φ ^ 2 =
      4 * (x * y) ^ 2 * Real.tan φ ^ 2 / (x + y) ^ 2 := by
    have h1 : (y / (x + y)) * x + (x / (x + y)) * y = (2 * (x * y)) / (x + y) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; ring
    rw [h1, div_pow, div_mul_eq_mul_div]; congr 1; ring
  rw [hlhs, hrhs] at h
  have hmul : x * y * (x - y) ^ 2 ≤ 4 * (x * y) ^ 2 * Real.tan φ ^ 2 :=
    (div_le_div_iff_of_pos_right hsum2).mp h
  have hxy : 0 < x * y := mul_pos hx hy
  have hdiff_sq : (x - y) ^ 2 ≤ 4 * (x * y) * Real.tan φ ^ 2 := by nlinarith
  have hcos2 : 0 < Real.cos φ ^ 2 := sq_pos_of_pos hc
  rw [Real.tan_eq_sin_div_cos, div_pow, mul_div_assoc'] at hdiff_sq
  have h1 : (x - y) ^ 2 * Real.cos φ ^ 2 ≤ 4 * (x * y) * Real.sin φ ^ 2 :=
    (le_div_iff₀ hcos2).mp hdiff_sq
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hsin_sq : (x - y) ^ 2 ≤ Real.sin φ ^ 2 * (x + y) ^ 2 := by nlinarith [hcsq]
  have hlin : x - y ≤ Real.sin φ * (x + y) := by
    have hnn : 0 ≤ Real.sin φ * (x + y) := by positivity
    nlinarith
  unfold K_p
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-! ## Lemma 1: Mohr--Coulomb Plane-Traction Equivalence -/

/-- **Lemma 1 (Cohesionless Mohr--Coulomb Plane-Traction Equivalence).**
For any symmetric `σ ∈ Sym³` and `φ ∈ (0, π/2)`, `σ ∈ C_MC(φ, 0)` if and only if
`σ_nn ≥ 0` and `|τ_n| ≤ σ_nn tan φ` for every unit vector `n ∈ S²`. -/
theorem lemma_1_mc_equiv_zero {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : σ.IsHermitian) :
    InMohrCoulombZero φ σ ↔
      ∀ n : Vec3, vec3NormSq n = 1 →
        0 ≤ normalStress σ n ∧ vec3Norm (shearTraction σ n) ≤ normalStress σ n * Real.tan φ := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have htan := tan_pos_of_mem_Ioo hφ
  have hKp_pos := K_p_pos hφ
  constructor
  · rintro ⟨hσ', hnonneg, hratio⟩ n hn
    have hnn : 0 ≤ normalStress σ n := normalStress_ge_min_eig hσ hn (fun i => hnonneg i)
    refine ⟨hnn, ?_⟩
    set lam1 : ℝ := Finset.univ.sup' Finset.univ_nonempty hσ.eigenvalues
    set lam3 : ℝ := Finset.univ.inf' Finset.univ_nonempty hσ.eigenvalues
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hσ.eigenvalues
    obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hσ.eigenvalues
    have hlam1_eq : lam1 = hσ.eigenvalues i₁ := hi₁
    have hlam3_eq : lam3 = hσ.eigenvalues i₃ := hi₃
    have hlam3_nonneg : 0 ≤ lam3 := by rw [hlam3_eq]; exact hnonneg i₃
    have hlam_le : ∀ i : Fin 3, hσ.eigenvalues i ≤ lam1 :=
      fun i => Finset.le_sup' hσ.eigenvalues (Finset.mem_univ i)
    have hlam_ge : ∀ i : Fin 3, lam3 ≤ hσ.eigenvalues i :=
      fun i => Finset.inf'_le hσ.eigenvalues (Finset.mem_univ i)
    have hlam_ratio : lam1 ≤ K_p φ * lam3 := by
      rw [hlam1_eq, hlam3_eq]; exact hratio i₁ i₃
    by_cases hlam30 : lam3 = 0
    · have hall0 : ∀ i : Fin 3, hσ.eigenvalues i = 0 := fun i => by
        have h1 := hnonneg i
        have h2 : hσ.eigenvalues i ≤ 0 := by
          calc hσ.eigenvalues i ≤ lam1 := hlam_le i
            _ ≤ K_p φ * lam3 := hlam_ratio
            _ = 0 := by rw [hlam30, mul_zero]
        linarith
      have hσ0 : σ = 0 := hσ.eigenvalues_eq_zero_iff.mp (funext hall0)
      simp [hσ0, normalStress, shearTraction, vec3Norm, vec3NormSq]
    · have hlam3_pos : 0 < lam3 := lt_of_le_of_ne hlam3_nonneg (Ne.symm hlam30)
      have hlam1_pos : 0 < lam1 := lt_of_lt_of_le hlam3_pos (by rw [hlam3_eq]; exact hlam_le i₃)
      have hsum_w : ∑ i : Fin 3, ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 = 1 := by
        rw [spectral_weights_sum hσ n, hn]
      set s := normalStress σ n
      have hquad : vec3NormSq (σ.mulVec n) ≤ (lam1 + lam3) * s - lam1 * lam3 := by
        have hs_eq : s = ∑ i : Fin 3,
            hσ.eigenvalues i * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 :=
          spectral_normalStress hσ n
        rw [spectral_mulVec_normSq hσ n]
        calc ∑ i : Fin 3, hσ.eigenvalues i ^ 2 * ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2
            ≤ ∑ i : Fin 3, ((lam1 + lam3) * hσ.eigenvalues i - lam1 * lam3) *
                ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2 := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hi_le := hlam_le i
              have hi_ge := hlam_ge i
              have hfac : (lam1 - hσ.eigenvalues i) * (hσ.eigenvalues i - lam3) ≥ 0 :=
                mul_nonneg (by linarith) (by linarith)
              exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          _ = (lam1 + lam3) * (∑ i : Fin 3, hσ.eigenvalues i *
                ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2) -
              lam1 * lam3 * (∑ i : Fin 3, ((hσ.eigenvectorUnitary : Mat3)ᵀ.mulVec n i) ^ 2) := by
              simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (lam1 + lam3) * s - lam1 * lam3 := by rw [← hs_eq, hsum_w, mul_one]
      have hshear_sq : vec3NormSq (shearTraction σ n) ≤ (s * Real.tan φ) ^ 2 := by
        rw [vec3NormSq_shearTraction hn]
        exact mc_shear_bound_aux hs hs1 hc hlam3_pos (by rw [hlam3_eq]; exact hlam_le i₃) hlam_ratio hquad
      calc vec3Norm (shearTraction σ n)
          = Real.sqrt (vec3NormSq (shearTraction σ n)) := rfl
        _ ≤ Real.sqrt ((s * Real.tan φ) ^ 2) := Real.sqrt_le_sqrt hshear_sq
        _ = s * Real.tan φ := Real.sqrt_sq (mul_nonneg hnn htan.le)
  · intro hplane
    refine ⟨hσ, ?_, ?_⟩
    · intro i
      have h := (hplane (⇑(hσ.eigenvectorBasis i)) (eigenvector_unit hσ i)).1
      rwa [normalStress_eigenvector hσ i] at h
    · intro i j
      have hi0 : 0 ≤ hσ.eigenvalues i := by
        have h := (hplane (⇑(hσ.eigenvectorBasis i)) (eigenvector_unit hσ i)).1
        rwa [normalStress_eigenvector hσ i] at h
      have hj0 : 0 ≤ hσ.eigenvalues j := by
        have h := (hplane (⇑(hσ.eigenvectorBasis j)) (eigenvector_unit hσ j)).1
        rwa [normalStress_eigenvector hσ j] at h
      by_cases hle : hσ.eigenvalues i ≤ hσ.eigenvalues j
      · have hKp1 := K_p_gt_one hφ
        nlinarith
      · push Not at hle
        have hij : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hle
        have hi_pos : 0 < hσ.eigenvalues i := lt_of_le_of_lt hj0 hle
        set ui : Vec3 := ⇑(hσ.eigenvectorBasis i)
        set uj : Vec3 := ⇑(hσ.eigenvectorBasis j)
        have hui : dotProduct ui ui = 1 := eigenvector_unit hσ i
        have huj : dotProduct uj uj = 1 := eigenvector_unit hσ j
        have huij : dotProduct ui uj = 0 := eigenvector_orthog hσ hij
        have huji : dotProduct uj ui = 0 := by rw [dotProduct_comm]; exact huij
        have hσui : σ.mulVec ui = hσ.eigenvalues i • ui := hσ.mulVec_eigenvectorBasis i
        have hσuj : σ.mulVec uj = hσ.eigenvalues j • uj := hσ.mulVec_eigenvectorBasis j
        have htest : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
            a ^ 2 * b ^ 2 * (hσ.eigenvalues i - hσ.eigenvalues j) ^ 2 ≤
              (a ^ 2 * hσ.eigenvalues i + b ^ 2 * hσ.eigenvalues j) ^ 2 * Real.tan φ ^ 2 := by
          intro a b hab
          set n : Vec3 := a • ui + b • uj
          have hn1 : vec3NormSq n = 1 := by
            unfold vec3NormSq
            simp only [n, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hui, huj, huij, huji]
            nlinarith
          have hns : normalStress σ n = a ^ 2 * hσ.eigenvalues i + b ^ 2 * hσ.eigenvalues j := by
            unfold normalStress
            simp only [n, mulVec_add, mulVec_smul, hσui, hσuj, dotProduct_add, add_dotProduct,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, hui, huj, huij, huji]
            ring
          have hms : vec3NormSq (σ.mulVec n) =
              a ^ 2 * hσ.eigenvalues i ^ 2 + b ^ 2 * hσ.eigenvalues j ^ 2 := by
            unfold vec3NormSq
            simp only [n, mulVec_add, mulVec_smul, hσui, hσuj, dotProduct_add, add_dotProduct,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, hui, huj, huij, huji]
            ring
          have hpl := hplane n hn1
          have hsq : vec3NormSq (shearTraction σ n) ≤ (normalStress σ n * Real.tan φ) ^ 2 := by
            rw [← vec3Norm_sq]
            exact pow_le_pow_left₀ (vec3Norm_nonneg _) hpl.2 2
          rw [vec3NormSq_shearTraction hn1, hms, hns] at hsq
          have hdiff : (a ^ 2 * hσ.eigenvalues i ^ 2 + b ^ 2 * hσ.eigenvalues j ^ 2) -
              (a ^ 2 * hσ.eigenvalues i + b ^ 2 * hσ.eigenvalues j) ^ 2 =
              a ^ 2 * b ^ 2 * (hσ.eigenvalues i - hσ.eigenvalues j) ^ 2 := by
            nlinarith [hab]
          linarith
        by_cases hj_zero : hσ.eigenvalues j = 0
        · set ε : ℝ := 1 / (2 + Real.tan φ ^ 2)
          have hε_pos : 0 < ε := by positivity
          have hε_lt : ε < 1 := by
            rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (Real.tan φ)]
          have h := htest (Real.sqrt ε) (Real.sqrt (1 - ε)) (by
            rw [Real.sq_sqrt hε_pos.le, Real.sq_sqrt (by linarith)]; ring)
          rw [Real.sq_sqrt hε_pos.le, Real.sq_sqrt (by linarith), hj_zero] at h
          have h1 : ε * (1 - ε) * hσ.eigenvalues i ^ 2 ≤ ε ^ 2 * hσ.eigenvalues i ^ 2 * Real.tan φ ^ 2 := by
            nlinarith
          have h2 : 1 - ε ≤ ε * Real.tan φ ^ 2 := by
            have hfac : 0 < ε * hσ.eigenvalues i ^ 2 := by positivity
            nlinarith
          have h3 : (2 + Real.tan φ ^ 2) * ε = 1 := by
            dsimp [ε]; field_simp [show (2 : ℝ) + Real.tan φ ^ 2 ≠ 0 by positivity]
          nlinarith
        · have hj_pos : 0 < hσ.eigenvalues j := lt_of_le_of_ne hj0 (Ne.symm hj_zero)
          set x : ℝ := hσ.eigenvalues i
          set y : ℝ := hσ.eigenvalues j
          set a := Real.sqrt (y / (x + y))
          set b := Real.sqrt (x / (x + y))
          have hsum_pos : 0 < x + y := by linarith
          have ha2 : a ^ 2 = y / (x + y) := Real.sq_sqrt (div_nonneg hj_pos.le hsum_pos.le)
          have hb2 : b ^ 2 = x / (x + y) := Real.sq_sqrt (div_nonneg hi_pos.le hsum_pos.le)
          have hab : a ^ 2 + b ^ 2 = 1 := by
            rw [ha2, hb2, ← add_div, add_comm y x, div_self hsum_pos.ne']
          have h := htest a b hab
          change a ^ 2 * b ^ 2 * (x - y) ^ 2 ≤ (a ^ 2 * x + b ^ 2 * y) ^ 2 * Real.tan φ ^ 2 at h
          rw [ha2, hb2] at h
          exact mc_ratio_of_tan_aux hs hs1 hc hi_pos hj_pos hle h

lemma normalStress_add_smul_one {σ : Mat3} {a : ℝ} {n : Vec3} (hn : vec3NormSq n = 1) :
    normalStress (σ + a • (1 : Mat3)) n = normalStress σ n + a := by
  unfold normalStress
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hn' : dotProduct n n = 1 := hn
  rw [hn', mul_one]

lemma shearTraction_add_smul_one {σ : Mat3} {a : ℝ} {n : Vec3} (hn : vec3NormSq n = 1) :
    shearTraction (σ + a • (1 : Mat3)) n = shearTraction σ n := by
  unfold shearTraction
  rw [add_mulVec, smul_mulVec, one_mulVec, normalStress_add_smul_one hn, add_smul]
  ext i
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]

lemma isHermitian_add_smul_one {σ : Mat3} (hσ : σ.IsHermitian) (a : ℝ) :
    (σ + a • (1 : Mat3)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_trivial, hσ.eq]

/-- **Lemma 1 (General Cohesive Mohr--Coulomb Plane-Traction Equivalence).**
For any symmetric `σ ∈ Sym³`, `φ ∈ (0, π/2)`, and `c ≥ 0`, `σ ∈ C_MC(φ, c)` if and only if
`σ_nn ≥ -c cot φ` and `|τ_n| ≤ σ_nn tan φ + c` for every unit vector `n ∈ S²`. -/
theorem lemma_1_mc_equiv {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : σ.IsHermitian) :
    InMohrCoulomb φ c σ ↔
      ∀ n : Vec3, vec3NormSq n = 1 →
        -c / Real.tan φ ≤ normalStress σ n ∧
        vec3Norm (shearTraction σ n) ≤ normalStress σ n * Real.tan φ + c := by
  have htan := tan_pos_of_mem_Ioo hφ
  unfold InMohrCoulomb
  rw [lemma_1_mc_equiv_zero hφ (isHermitian_add_smul_one hσ (c / Real.tan φ))]
  refine forall_congr' fun n => imp_congr_right fun hn => ?_
  rw [normalStress_add_smul_one hn, shearTraction_add_smul_one hn]
  have hmul : (normalStress σ n + c / Real.tan φ) * Real.tan φ =
      normalStress σ n * Real.tan φ + c := by
    field_simp [htan.ne']
  rw [hmul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by rw [neg_div] at *; linarith, h2⟩

/-! ## Cone Trace Bounds and Zero-Trace Vanishing (for Corollary 2B.1) -/

/-- For every `σ ∈ C_MC(φ, 0)` and every unit vector `n`, `Tr(σ) ≤ (2 K_p(φ) + 1) σ_nn`. -/
theorem mc_trace_le_mul_normalStress {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : InMohrCoulombZero φ σ) {n : Vec3} (hn : vec3NormSq n = 1) :
    σ.trace ≤ (2 * K_p φ + 1) * normalStress σ n := by
  rcases hσ with ⟨hh, hnonneg, hratio⟩
  obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hh.eigenvalues
  set lam3 := Finset.univ.inf' Finset.univ_nonempty hh.eigenvalues
  have hlam3_le : ∀ i : Fin 3, lam3 ≤ hh.eigenvalues i :=
    fun i => Finset.inf'_le hh.eigenvalues (Finset.mem_univ i)
  have hns : lam3 ≤ normalStress σ n := normalStress_ge_min_eig hh hn hlam3_le
  have htr : σ.trace = ∑ i : Fin 3, hh.eigenvalues i := by
    simpa using hh.trace_eq_sum_eigenvalues
  have hKp := K_p_pos hφ
  have hsum : ∑ i : Fin 3, hh.eigenvalues i ≤ (2 * K_p φ + 1) * lam3 := by
    rw [Fin.sum_univ_three]
    have h0 : hh.eigenvalues 0 ≤ K_p φ * lam3 := by rw [hi₃]; exact hratio 0 i₃
    have h1 : hh.eigenvalues 1 ≤ K_p φ * lam3 := by rw [hi₃]; exact hratio 1 i₃
    have h2 : hh.eigenvalues 2 ≤ K_p φ * lam3 := by rw [hi₃]; exact hratio 2 i₃
    fin_cases i₃ <;> simp at hi₃ <;> linarith
  calc σ.trace = ∑ i : Fin 3, hh.eigenvalues i := htr
    _ ≤ (2 * K_p φ + 1) * lam3 := hsum
    _ ≤ (2 * K_p φ + 1) * normalStress σ n :=
      mul_le_mul_of_nonneg_left hns (by linarith)

/-- Every `σ ∈ C_MC(φ, 0)` has nonnegative trace. -/
lemma mc_trace_nonneg {φ : ℝ} {σ : Mat3} (hσ : InMohrCoulombZero φ σ) : 0 ≤ σ.trace := by
  rcases hσ with ⟨hh, hnonneg, _⟩
  rw [show σ.trace = ∑ i : Fin 3, hh.eigenvalues i by simpa using hh.trace_eq_sum_eigenvalues]
  exact Finset.sum_nonneg (fun i _ => hnonneg i)

/-- Every `σ ∈ C_MC(φ, 0)` with `Tr(σ) = 0` vanishes identically. -/
theorem mc_eq_zero_of_trace_eq_zero {φ : ℝ} {σ : Mat3} (hσ : InMohrCoulombZero φ σ)
    (htr : σ.trace = 0) : σ = 0 := by
  rcases hσ with ⟨hh, hnonneg, _⟩
  rw [show σ.trace = ∑ i : Fin 3, hh.eigenvalues i by simpa using hh.trace_eq_sum_eigenvalues] at htr
  have hall : ∀ i : Fin 3, hh.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp htr i (Finset.mem_univ i)
  exact hh.eigenvalues_eq_zero_iff.mp (funext hall)

end GranularArching
