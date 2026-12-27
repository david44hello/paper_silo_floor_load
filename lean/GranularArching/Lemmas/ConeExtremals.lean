-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.MohrCoulomb

/-!
# Lemma 2: Exact Linear-Form Extremals on the 3D Mohr--Coulomb Cone

Proves **Lemma 2** directly from Mathlib's real spectral theorem (`Matrix.IsHermitian.spectral_theorem`)
with **zero** external von Neumann trace hypothesis:
- **Lemma 2(1)** (`lemma_2_upper`): `∀ σ ∈ C_MC(φ, 0), Tr(A σ) ≤ 0` if and only if
  `K_p(φ) ∑_{a_i > 0} a_i + ∑_{a_i < 0} a_i ≤ 0`.
- **Lemma 2(2)** (`lemma_2_lower`): `∀ σ ∈ C_MC(φ, 0), 0 ≤ Tr(A σ)` if and only if
  `0 ≤ ∑_{a_i > 0} a_i + K_p(φ) ∑_{a_i < 0} a_i`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace GranularArching

/-- Eigenbasis trace identity: for any symmetric `A`, `Tr(A σ) = ∑_i a_i (u_i · σ u_i)`. -/
lemma trace_mul_eq_sum_eigenvalues {A : Mat3} (hA : A.IsHermitian) (σ : Mat3) :
    (A * σ).trace = ∑ i : Fin 3, hA.eigenvalues i * normalStress σ (⇑(hA.eigenvectorBasis i)) := by
  set U : Mat3 := (hA.eigenvectorUnitary : Mat3)
  have hspec := real_spectral_eq hA
  calc (A * σ).trace
      = (U * Matrix.diagonal hA.eigenvalues * Uᵀ * σ).trace := by rw [← hspec]
    _ = (U * (Matrix.diagonal hA.eigenvalues * Uᵀ * σ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal hA.eigenvalues * Uᵀ * σ * U).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (Matrix.diagonal hA.eigenvalues * (Uᵀ * σ * U)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ∑ i : Fin 3, hA.eigenvalues i * (Uᵀ * σ * U) i i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
    _ = ∑ i : Fin 3, hA.eigenvalues i * normalStress σ (⇑(hA.eigenvectorBasis i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        unfold normalStress
        have hcol : ∀ k, U k i = ⇑(hA.eigenvectorBasis i) k := fun k => by
          simp [U]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, hcol]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Witness matrix `U * diag(μ) * Uᵀ` with `1 ≤ μ_i ≤ K_p(φ)` belongs to `C_MC(φ, 0)`. -/
lemma conj_diagonal_mem_mc {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (U : Matrix.unitaryGroup (Fin 3) ℝ) (μ : Fin 3 → ℝ)
    (hμ_ge : ∀ i, 1 ≤ μ i) (hμ_le : ∀ i, μ i ≤ K_p φ) :
    InMohrCoulombZero φ ((U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ) := by
  set σ : Mat3 := (U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ
  have hσ_herm : σ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [σ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  rw [lemma_1_mc_equiv_zero hφ hσ_herm]
  intro n hn
  set w : Vec3 := (U : Mat3)ᵀ.mulVec n
  have hsum_w : ∑ i : Fin 3, w i ^ 2 = 1 := by
    have hdot : dotProduct w w = dotProduct n n := by
      calc dotProduct ((U : Mat3)ᵀ.mulVec n) ((U : Mat3)ᵀ.mulVec n)
          = dotProduct n ((U : Mat3).mulVec ((U : Mat3)ᵀ.mulVec n)) := by
            rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
        _ = dotProduct n (((U : Mat3) * (U : Mat3)ᵀ).mulVec n) := by rw [mulVec_mulVec]
        _ = dotProduct n n := by rw [real_unitary_mul_transpose_self, one_mulVec]
    have h1 : ∑ i : Fin 3, w i ^ 2 = dotProduct w w := by
      simp [dotProduct, sq]
    rw [h1, hdot]; exact hn
  have hns : normalStress σ n = ∑ i : Fin 3, μ i * w i ^ 2 := by
    unfold normalStress
    dsimp only [σ]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have h1 : n ᵥ* (U : Mat3) = w := by rw [← mulVec_transpose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hms : vec3NormSq (σ.mulVec n) = ∑ i : Fin 3, μ i ^ 2 * w i ^ 2 := by
    unfold vec3NormSq
    dsimp only [σ]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    set v : Vec3 := (Matrix.diagonal μ).mulVec w
    have hdot : dotProduct ((U : Mat3).mulVec v) ((U : Mat3).mulVec v) = dotProduct v v := by
      calc dotProduct ((U : Mat3).mulVec v) ((U : Mat3).mulVec v)
          = dotProduct v ((U : Mat3)ᵀ.mulVec ((U : Mat3).mulVec v)) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        _ = dotProduct v (((U : Mat3)ᵀ * (U : Mat3)).mulVec v) := by rw [← mulVec_mulVec]
        _ = dotProduct v v := by rw [real_unitary_transpose_mul_self, one_mulVec]
    rw [hdot]
    simp only [dotProduct, v, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs_ge1 : 1 ≤ normalStress σ n := by
    rw [hns]
    calc (1 : ℝ) = ∑ i : Fin 3, 1 * w i ^ 2 := by simp [hsum_w]
      _ ≤ ∑ i : Fin 3, μ i * w i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hμ_ge i) (sq_nonneg _)
  have hnn : 0 ≤ normalStress σ n := by linarith
  refine ⟨hnn, ?_⟩
  have htan := tan_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hKp := K_p_pos hφ
  set s := normalStress σ n
  have hquad : vec3NormSq (σ.mulVec n) ≤ (K_p φ + 1) * s - K_p φ := by
    rw [hms, hns]
    calc ∑ i : Fin 3, μ i ^ 2 * w i ^ 2
        ≤ ∑ i : Fin 3, ((K_p φ + 1) * μ i - K_p φ) * w i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hμ_ge i; have h2 := hμ_le i
          have hfac : (K_p φ - μ i) * (μ i - 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (K_p φ + 1) * (∑ i : Fin 3, μ i * w i ^ 2) - K_p φ * (∑ i : Fin 3, w i ^ 2) := by
          simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (K_p φ + 1) * (∑ i : Fin 3, μ i * w i ^ 2) - K_p φ := by rw [hsum_w, mul_one]
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hkey : Real.cos φ ^ 2 * (K_p φ + 1) ^ 2 = 4 * K_p φ := by
    unfold K_p
    have h1 : (1 : ℝ) - Real.sin φ ≠ 0 := by linarith
    rw [hcsq]; field_simp [h1]; ring
  have hmain : Real.cos φ ^ 2 * ((K_p φ + 1) * s - K_p φ) ≤ s ^ 2 := by
    nlinarith [sq_nonneg ((K_p φ + 1) * s - 2 * K_p φ), hkey]
  have hshear_sq : vec3NormSq (shearTraction σ n) ≤ (s * Real.tan φ) ^ 2 := by
    rw [vec3NormSq_shearTraction hn, Real.tan_eq_sin_div_cos]
    have hcos2 : 0 < Real.cos φ ^ 2 := sq_pos_of_pos hc
    have h2 : Real.cos φ ^ 2 * vec3NormSq (σ.mulVec n) ≤ s ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hquad hcos2.le) hmain
    have h1 : (vec3NormSq (σ.mulVec n) - s ^ 2) * Real.cos φ ^ 2 ≤ Real.sin φ ^ 2 * s ^ 2 := by
      nlinarith [hcsq]
    have hdiv := (le_div_iff₀ hcos2).mpr h1
    have heq : Real.sin φ ^ 2 * s ^ 2 / Real.cos φ ^ 2 = (s * (Real.sin φ / Real.cos φ)) ^ 2 := by
      ring
    linarith
  calc vec3Norm (shearTraction σ n)
      = Real.sqrt (vec3NormSq (shearTraction σ n)) := rfl
    _ ≤ Real.sqrt ((s * Real.tan φ) ^ 2) := Real.sqrt_le_sqrt hshear_sq
    _ = s * Real.tan φ := Real.sqrt_sq (mul_nonneg hnn htan.le)

/-- **Lemma 2(1) (Upper Linear-Form Extremal on `C_MC(φ, 0)`).**
For any symmetric `A ∈ Sym³` and `φ ∈ (0, π/2)`, `Tr(A σ) ≤ 0` for all `σ ∈ C_MC(φ, 0)`
if and only if `K_p(φ) ∑_{a_i > 0} a_i + ∑_{a_i < 0} a_i ≤ 0`. -/
theorem lemma_2_upper {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {A : Mat3} (hA : A.IsHermitian) :
    (∀ σ : Mat3, InMohrCoulombZero φ σ → (A * σ).trace ≤ 0) ↔
      K_p φ * (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => 0 < hA.eigenvalues i), hA.eigenvalues i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => hA.eigenvalues i < 0), hA.eigenvalues i) ≤ 0 := by
  have hKp_gt := K_p_gt_one hφ
  have hsum_eq :
      K_p φ * (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => 0 < hA.eigenvalues i), hA.eigenvalues i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => hA.eigenvalues i < 0), hA.eigenvalues i) =
      ∑ i : Fin 3, hA.eigenvalues i * (if 0 < hA.eigenvalues i then K_p φ else 1) := by
    rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin 3,
        (if 0 < hA.eigenvalues i then K_p φ * hA.eigenvalues i else 0) +
        (if hA.eigenvalues i < 0 then hA.eigenvalues i else 0) =
        hA.eigenvalues i * (if 0 < hA.eigenvalues i then K_p φ else 1) := fun i => by
      rcases lt_trichotomy (hA.eigenvalues i) 0 with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, not_lt.mpr hgt.le, mul_comm]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsplit i
  rw [hsum_eq]
  constructor
  · intro hall
    set μ : Fin 3 → ℝ := fun i => if 0 < hA.eigenvalues i then K_p φ else 1
    set U := hA.eigenvectorUnitary
    set σ : Mat3 := (U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ
    have hσ_mem : InMohrCoulombZero φ σ := by
      refine conj_diagonal_mem_mc hφ U μ ?_ ?_
      · intro i; dsimp [μ]; split_ifs <;> linarith
      · intro i; dsimp [μ]; split_ifs <;> linarith
    have htr_le := hall σ hσ_mem
    have htr_val : (A * σ).trace = ∑ i : Fin 3, hA.eigenvalues i * μ i := by
      conv_lhs => rw [real_spectral_eq hA]
      calc ((U : Mat3) * Matrix.diagonal hA.eigenvalues * (U : Mat3)ᵀ *
            ((U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ)).trace
          = ((U : Mat3) * (Matrix.diagonal hA.eigenvalues * ((U : Mat3)ᵀ * (U : Mat3)) *
              Matrix.diagonal μ * (U : Mat3)ᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((U : Mat3) * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal μ * (U : Mat3)ᵀ)).trace := by
            rw [real_unitary_transpose_mul_self, Matrix.mul_one]
        _ = (Matrix.diagonal hA.eigenvalues * Matrix.diagonal μ * ((U : Mat3)ᵀ * (U : Mat3))).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal hA.eigenvalues * Matrix.diagonal μ).trace := by
            rw [real_unitary_transpose_mul_self, Matrix.mul_one]
        _ = ∑ i : Fin 3, hA.eigenvalues i * μ i := by
            simp [Matrix.trace, Matrix.diag]
    rwa [htr_val] at htr_le
  · intro hcond σ hσ
    rcases hσ with ⟨hh, hnonneg, hratio⟩
    obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hh.eigenvalues
    set lam3 := Finset.univ.inf' Finset.univ_nonempty hh.eigenvalues
    have hlam3_nn : 0 ≤ lam3 := by rw [hi₃]; exact hnonneg i₃
    have hlam_ge : ∀ j : Fin 3, lam3 ≤ hh.eigenvalues j :=
      fun j => Finset.inf'_le hh.eigenvalues (Finset.mem_univ j)
    have hlam_le : ∀ j : Fin 3, hh.eigenvalues j ≤ K_p φ * lam3 := fun j => by
      rw [hi₃]; exact hratio j i₃
    rw [trace_mul_eq_sum_eigenvalues hA σ]
    calc ∑ i : Fin 3, hA.eigenvalues i * normalStress σ (⇑(hA.eigenvectorBasis i))
        ≤ ∑ i : Fin 3, hA.eigenvalues i * ((if 0 < hA.eigenvalues i then K_p φ else 1) * lam3) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hu := eigenvector_unit hA i
          have hge := normalStress_ge_min_eig hh hu hlam_ge
          have hle := normalStress_le_max_eig hh hu hlam_le
          split_ifs with hpos
          · exact mul_le_mul_of_nonneg_left hle hpos.le
          · push Not at hpos
            rw [one_mul]
            exact mul_le_mul_of_nonpos_left hge hpos
      _ = (∑ i : Fin 3, hA.eigenvalues i * (if 0 < hA.eigenvalues i then K_p φ else 1)) * lam3 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcond hlam3_nn

/-- **Lemma 2(2) (Lower Linear-Form Extremal on `C_MC(φ, 0)`).**
For any symmetric `A ∈ Sym³` and `φ ∈ (0, π/2)`, `0 ≤ Tr(A σ)` for all `σ ∈ C_MC(φ, 0)`
if and only if `0 ≤ ∑_{a_i > 0} a_i + K_p(φ) ∑_{a_i < 0} a_i`. -/
theorem lemma_2_lower {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {A : Mat3} (hA : A.IsHermitian) :
    (∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A * σ).trace) ↔
      0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => 0 < hA.eigenvalues i), hA.eigenvalues i) +
      K_p φ * (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => hA.eigenvalues i < 0), hA.eigenvalues i) := by
  have hKp_gt := K_p_gt_one hφ
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => 0 < hA.eigenvalues i), hA.eigenvalues i) +
      K_p φ * (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => hA.eigenvalues i < 0), hA.eigenvalues i) =
      ∑ i : Fin 3, hA.eigenvalues i * (if 0 < hA.eigenvalues i then 1 else K_p φ) := by
    rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin 3,
        (if 0 < hA.eigenvalues i then hA.eigenvalues i else 0) +
        (if hA.eigenvalues i < 0 then K_p φ * hA.eigenvalues i else 0) =
        hA.eigenvalues i * (if 0 < hA.eigenvalues i then 1 else K_p φ) := fun i => by
      rcases lt_trichotomy (hA.eigenvalues i) 0 with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le, mul_comm]
      · simp [heq]
      · simp [hgt, not_lt.mpr hgt.le]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsplit i
  rw [hsum_eq]
  constructor
  · intro hall
    set μ : Fin 3 → ℝ := fun i => if 0 < hA.eigenvalues i then 1 else K_p φ
    set U := hA.eigenvectorUnitary
    set σ : Mat3 := (U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ
    have hσ_mem : InMohrCoulombZero φ σ := by
      refine conj_diagonal_mem_mc hφ U μ ?_ ?_
      · intro i; dsimp [μ]; split_ifs <;> linarith
      · intro i; dsimp [μ]; split_ifs <;> linarith
    have htr_ge := hall σ hσ_mem
    have htr_val : (A * σ).trace = ∑ i : Fin 3, hA.eigenvalues i * μ i := by
      conv_lhs => rw [real_spectral_eq hA]
      calc ((U : Mat3) * Matrix.diagonal hA.eigenvalues * (U : Mat3)ᵀ *
            ((U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ)).trace
          = ((U : Mat3) * (Matrix.diagonal hA.eigenvalues * ((U : Mat3)ᵀ * (U : Mat3)) *
              Matrix.diagonal μ * (U : Mat3)ᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((U : Mat3) * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal μ * (U : Mat3)ᵀ)).trace := by
            rw [real_unitary_transpose_mul_self, Matrix.mul_one]
        _ = (Matrix.diagonal hA.eigenvalues * Matrix.diagonal μ * ((U : Mat3)ᵀ * (U : Mat3))).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal hA.eigenvalues * Matrix.diagonal μ).trace := by
            rw [real_unitary_transpose_mul_self, Matrix.mul_one]
        _ = ∑ i : Fin 3, hA.eigenvalues i * μ i := by
            simp [Matrix.trace, Matrix.diag]
    rwa [htr_val] at htr_ge
  · intro hcond σ hσ
    rcases hσ with ⟨hh, hnonneg, hratio⟩
    obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hh.eigenvalues
    set lam3 := Finset.univ.inf' Finset.univ_nonempty hh.eigenvalues
    have hlam3_nn : 0 ≤ lam3 := by rw [hi₃]; exact hnonneg i₃
    have hlam_ge : ∀ j : Fin 3, lam3 ≤ hh.eigenvalues j :=
      fun j => Finset.inf'_le hh.eigenvalues (Finset.mem_univ j)
    have hlam_le : ∀ j : Fin 3, hh.eigenvalues j ≤ K_p φ * lam3 := fun j => by
      rw [hi₃]; exact hratio j i₃
    rw [trace_mul_eq_sum_eigenvalues hA σ]
    calc 0 ≤ (∑ i : Fin 3, hA.eigenvalues i * (if 0 < hA.eigenvalues i then 1 else K_p φ)) * lam3 :=
          mul_nonneg hcond hlam3_nn
      _ = ∑ i : Fin 3, hA.eigenvalues i * ((if 0 < hA.eigenvalues i then 1 else K_p φ) * lam3) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin 3, hA.eigenvalues i * normalStress σ (⇑(hA.eigenvectorBasis i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hu := eigenvector_unit hA i
          have hge := normalStress_ge_min_eig hh hu hlam_ge
          have hle := normalStress_le_max_eig hh hu hlam_le
          split_ifs with hpos
          · rw [one_mul]; exact mul_le_mul_of_nonneg_left hge hpos.le
          · push Not at hpos
            exact mul_le_mul_of_nonpos_left hle hpos

end GranularArching
