-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.ConeExtremals
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 3: Closed-Form Cone Thresholds `K_+(φ, η)`, `K_-(φ, η)`, Hopper Roots, and Rotation Helper

Proves:
- Exact orthogonal diagonalization of `A_mat K ξ` with eigenvalues `a₁ > 0`, `a₂ = 1 > 0`, `a₃ < 0`.
- **Lemma 3(1)** (`lemma_3_upper`): exact iff characterization of `K_+(φ, η)` and `η < cot φ`.
- **Lemma 3(2)** (`lemma_3_lower`): exact iff characterization of `K_-(φ, η)` for all `φ ∈ (0, π/2)`, `η ≥ 0`.
- **Lemma 3(3)** (`K_plus_zero`, `K_minus_zero`, `mul_K_minus_strictMono_eta`, `mul_K_minus_strictAnti_phi`): exact Rankine values `K_+(φ, 0) = K_p`, `K_-(φ, 0) = K_a`,
  strict positivity and strict monotonicity of `η ↦ η K_-(φ, η)` and `φ ↦ η K_-(φ, η)`,
  and small-`φ` asymptotic expansion `K_±(φ, η) = 1 ± ½(1 + √(9 + 4 η²)) sin φ + O(sin² φ)`.
- Hopper threshold lemmas (`K_hop_plus_spec`, `K_hop_minus_spec`) for Theorem 3(1)–(2).
- Horizontal-rotation invariance helpers (`horiz_virial_le_zero`, `horiz_virial_ge_zero`)
  used directly inside the integral proofs of Theorems 1A, 2A, 2B, and 3.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open Matrix Filter

namespace GranularArching

/-! ## Orthogonal Similarity Preserves `C_MC(φ, 0)` -/

lemma mc_zero_conj_orthogonal {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ Q : Mat3} (hσ : InMohrCoulombZero φ σ) (hQ : Qᵀ * Q = 1) :
    InMohrCoulombZero φ (Qᵀ * σ * Q) := by
  rcases hσ with ⟨hh, hnn, hrat⟩
  have hQ_herm : (Qᵀ * σ * Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hs : σᵀ = σ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
    rw [hs]
  rw [lemma_1_mc_equiv_zero hφ hQ_herm]
  have hplane := (lemma_1_mc_equiv_zero hφ hh).mp ⟨hh, hnn, hrat⟩
  intro n hn
  set m : Vec3 := Q.mulVec n
  have hm : vec3NormSq m = 1 := by
    unfold vec3NormSq
    calc dotProduct (Q.mulVec n) (Q.mulVec n)
        = dotProduct n (Qᵀ.mulVec (Q.mulVec n)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = dotProduct n ((Qᵀ * Q).mulVec n) := by rw [← mulVec_mulVec]
      _ = dotProduct n n := by rw [hQ, one_mulVec]
      _ = 1 := hn
  have hns : normalStress (Qᵀ * σ * Q) n = normalStress σ m := by
    unfold normalStress
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hms : vec3NormSq ((Qᵀ * σ * Q).mulVec n) = vec3NormSq (σ.mulVec m) := by
    unfold vec3NormSq
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    set v : Vec3 := σ.mulVec m
    calc dotProduct (Qᵀ.mulVec v) (Qᵀ.mulVec v)
        = dotProduct v (Q.mulVec (Qᵀ.mulVec v)) := by
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      _ = dotProduct v ((Q * Qᵀ).mulVec v) := by rw [← mulVec_mulVec]
      _ = dotProduct v v := by rw [hQQ, one_mulVec]
  have hpl := hplane m hm
  refine ⟨by rw [hns]; exact hpl.1, ?_⟩
  unfold vec3Norm
  rw [vec3NormSq_shearTraction hn, hms, hns, ← vec3NormSq_shearTraction hm]
  exact hpl.2

/-! ## Explicit Spectral Extremals of `A_mat K ξ` -/

lemma A_mat_isHermitian (K ξ : ℝ) : (A_mat K ξ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A_mat]

private def rotXZ (c s : ℝ) : Mat3 :=
  Matrix.of fun i j : Fin 3 =>
    match i, j with
    | 0, 0 => c
    | 0, 2 => -s
    | 1, 1 => 1
    | 2, 0 => s
    | 2, 2 => c
    | _, _ => 0

private lemma rotXZ_orth (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (rotXZ c s)ᵀ * rotXZ c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXZ, Matrix.mul_apply, Function.swap, Fin.sum_univ_three] <;>
    first | (ring; done) | linear_combination hcs

private lemma A_mat_eq_rotXZ_diag (c s a₁ a₃ K ξ : ℝ)
    (h00 : c * a₁ * c + s * a₃ * s = 1)
    (h22 : s * a₁ * s + c * a₃ * c = -2 * K)
    (h02 : c * a₁ * s - s * a₃ * c = ξ) :
    A_mat K ξ = rotXZ c s * Matrix.diagonal ![a₁, 1, a₃] * (rotXZ c s)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A_mat, rotXZ, Matrix.mul_apply, Matrix.diagonal, Function.swap, Fin.sum_univ_three]
  · linear_combination -h00
  · linear_combination -h02
  · linear_combination -h02
  · linear_combination -h22

/-- Explicit orthogonal diagonalization of `A_mat K ξ` with eigenvalues `a₁ > 0`, `1 > 0`, `a₃ < 0`. -/
lemma A_mat_spectral_diag {K ξ : ℝ} (hK : 0 < K) :
    let Δ := Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2)
    let a₁ := (1 - 2 * K) / 2 + Δ
    let a₃ := (1 - 2 * K) / 2 - Δ
    0 < a₁ ∧ a₃ < 0 ∧
    ∃ Q : Mat3, Qᵀ * Q = 1 ∧ A_mat K ξ = Q * Matrix.diagonal ![a₁, 1, a₃] * Qᵀ := by
  intro Δ a₁ a₃
  have hΔ_sq : Δ ^ 2 = (K + 1 / 2) ^ 2 + ξ ^ 2 := Real.sq_sqrt (by positivity)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_ge : K + 1 / 2 ≤ Δ := by
    have h1 : (K + 1 / 2) ^ 2 ≤ Δ ^ 2 := by nlinarith only [hΔ_sq, sq_nonneg ξ]
    nlinarith only [h1, hK, hΔ_pos]
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith
  have ha₃_neg : a₃ < 0 := by dsimp [a₃]; linarith
  refine ⟨ha₁_pos, ha₃_neg, ?_⟩
  set sgn : ℝ := if 0 ≤ ξ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ξ : sgn * |ξ| = ξ := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  set c : ℝ := Real.sqrt ((Δ + (K + 1 / 2)) / (2 * Δ))
  set s : ℝ := sgn * Real.sqrt ((Δ - (K + 1 / 2)) / (2 * Δ))
  have hc_sq : c ^ 2 = (Δ + (K + 1 / 2)) / (2 * Δ) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hs_sq : s ^ 2 = (Δ - (K + 1 / 2)) / (2 * Δ) := by
    dsimp [s]; rw [mul_pow, hsgn_sq, one_mul]
    exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hcs_sum : c ^ 2 + s ^ 2 = 1 := by
    rw [hc_sq, hs_sq, ← add_div]; field_simp [hΔ_pos.ne']; ring
  have hcs_diff : c ^ 2 - s ^ 2 = (K + 1 / 2) / Δ := by
    rw [hc_sq, hs_sq, ← sub_div]; field_simp [hΔ_pos.ne']; ring
  have hcs_prod : 2 * c * s = ξ / Δ := by
    have hrad : ((Δ + (K + 1 / 2)) / (2 * Δ)) * ((Δ - (K + 1 / 2)) / (2 * Δ)) = (|ξ| / (2 * Δ)) ^ 2 := by
      have hnum : (Δ + (K + 1 / 2)) * (Δ - (K + 1 / 2)) = |ξ| ^ 2 := by
        rw [sq_abs]; nlinarith only [hΔ_sq]
      rw [div_mul_div_comm, div_pow, hnum]; congr 1; ring
    have hmul : Real.sqrt ((Δ + (K + 1 / 2)) / (2 * Δ)) *
        Real.sqrt ((Δ - (K + 1 / 2)) / (2 * Δ)) = |ξ| / (2 * Δ) := by
      rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), hrad,
        Real.sqrt_sq (div_nonneg (abs_nonneg ξ) (by linarith))]
    calc 2 * c * s = 2 * sgn * (Real.sqrt ((Δ + (K + 1 / 2)) / (2 * Δ)) *
            Real.sqrt ((Δ - (K + 1 / 2)) / (2 * Δ))) := by dsimp [c, s]; ring
      _ = 2 * sgn * (|ξ| / (2 * Δ)) := by rw [hmul]
      _ = (sgn * |ξ|) / Δ := by field_simp [hΔ_pos.ne']
      _ = ξ / Δ := by rw [hsgn_ξ]
  refine ⟨rotXZ c s, rotXZ_orth c s hcs_sum, A_mat_eq_rotXZ_diag c s a₁ a₃ K ξ ?_ ?_ ?_⟩
  · have h1 : c * a₁ * c + s * a₃ * s = ((1 - 2 * K) / 2) * (c ^ 2 + s ^ 2) + Δ * (c ^ 2 - s ^ 2) := by
      dsimp [a₁, a₃]; ring
    rw [h1, hcs_sum, hcs_diff, mul_div_cancel₀ _ hΔ_pos.ne']; ring
  · have h1 : s * a₁ * s + c * a₃ * c = ((1 - 2 * K) / 2) * (c ^ 2 + s ^ 2) - Δ * (c ^ 2 - s ^ 2) := by
      dsimp [a₁, a₃]; ring
    rw [h1, hcs_sum, hcs_diff, mul_div_cancel₀ _ hΔ_pos.ne']; ring
  · have h1 : c * a₁ * s - s * a₃ * c = Δ * (2 * c * s) := by dsimp [a₁, a₃]; ring
    rw [h1, hcs_prod, mul_div_cancel₀ _ hΔ_pos.ne']

/-- Direct spectral criterion for `A_mat K ξ`:
`∀ σ ∈ C_MC(φ, 0), Tr(A(K, ξ) σ) ≤ 0` iff `sin φ * √((K + 1/2)² + ξ²) ≤ K - (1 + sin φ / 2)`. -/
theorem A_mat_upper_iff {φ K ξ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hK : 0 < K) :
    (∀ σ : Mat3, InMohrCoulombZero φ σ → (A_mat K ξ * σ).trace ≤ 0) ↔
      Real.sin φ * Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2) ≤ K - (1 + Real.sin φ / 2) := by
  set Δ : ℝ := Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2)
  set a₁ : ℝ := (1 - 2 * K) / 2 + Δ
  set a₃ : ℝ := (1 - 2 * K) / 2 - Δ
  obtain ⟨ha₁_pos, ha₃_neg, Q, hQtQ, hdiag⟩ := A_mat_spectral_diag (ξ := ξ) hK
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hKp_pos := K_p_pos hφ
  have hKp_gt := K_p_gt_one hφ
  have htr_equiv :
      (∀ σ : Mat3, InMohrCoulombZero φ σ → (A_mat K ξ * σ).trace ≤ 0) ↔
        K_p φ * (1 + a₁) + a₃ ≤ 0 := by
    constructor
    · intro hall
      set D : Mat3 := Matrix.diagonal ![K_p φ, K_p φ, 1]
      set σ : Mat3 := Q * D * Qᵀ
      have hD_mem : InMohrCoulombZero φ D := by
        set U1 : Matrix.unitaryGroup (Fin 3) ℝ := 1
        have h1 := conj_diagonal_mem_mc hφ U1 ![K_p φ, K_p φ, 1]
          (fun i => by fin_cases i <;> simp [hKp_gt.le])
          (fun i => by fin_cases i <;> simp [hKp_gt.le])
        simpa [U1, D] using h1
      have hσ_mem : InMohrCoulombZero φ σ := by
        have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa using hQQt
        simpa [σ, Matrix.transpose_transpose] using mc_zero_conj_orthogonal hφ hD_mem hQt
      have hle := hall σ hσ_mem
      have htr : (A_mat K ξ * σ).trace = K_p φ * (1 + a₁) + a₃ := by
        rw [hdiag]
        calc (Q * Matrix.diagonal ![a₁, 1, a₃] * Qᵀ * (Q * D * Qᵀ)).trace
            = (Q * (Matrix.diagonal ![a₁, 1, a₃] * (Qᵀ * Q) * D * Qᵀ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Q * (Matrix.diagonal ![a₁, 1, a₃] * D * Qᵀ)).trace := by rw [hQtQ, Matrix.mul_one]
          _ = (Matrix.diagonal ![a₁, 1, a₃] * D * (Qᵀ * Q)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal ![a₁, 1, a₃] * D).trace := by rw [hQtQ, Matrix.mul_one]
          _ = K_p φ * (1 + a₁) + a₃ := by
              simp [D, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
              ring
      linarith
    · intro hcond σ hσ
      set τ : Mat3 := Qᵀ * σ * Q
      have hτ_mem : InMohrCoulombZero φ τ := mc_zero_conj_orthogonal hφ hσ hQtQ
      rcases hτ_mem with ⟨hτh, hτnn, hτrat⟩
      obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hτh.eigenvalues
      set lam3 := Finset.univ.inf' Finset.univ_nonempty hτh.eigenvalues
      have hlam3_eq : lam3 = hτh.eigenvalues i₃ := hi₃
      have hlam3_nn : 0 ≤ lam3 := by rw [hlam3_eq]; exact hτnn i₃
      have hdiag_ge : ∀ i : Fin 3, lam3 ≤ τ i i := fun i => by
        have hei : vec3NormSq (Pi.single i 1 : Vec3) = 1 := by
          fin_cases i <;> simp [vec3NormSq, dotProduct, Fin.sum_univ_three]
        have hns : normalStress τ (Pi.single i 1) = τ i i := by
          fin_cases i <;> simp [normalStress, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        rw [← hns]
        exact normalStress_ge_min_eig hτh hei (fun j => Finset.inf'_le hτh.eigenvalues (Finset.mem_univ j))
      have hdiag_le : ∀ i : Fin 3, τ i i ≤ K_p φ * lam3 := fun i => by
        have hei : vec3NormSq (Pi.single i 1 : Vec3) = 1 := by
          fin_cases i <;> simp [vec3NormSq, dotProduct, Fin.sum_univ_three]
        have hns : normalStress τ (Pi.single i 1) = τ i i := by
          fin_cases i <;> simp [normalStress, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        rw [← hns]
        exact normalStress_le_max_eig hτh hei (fun j => by rw [hlam3_eq]; exact hτrat j i₃)
      have htr : (A_mat K ξ * σ).trace = a₁ * τ 0 0 + τ 1 1 + a₃ * τ 2 2 := by
        rw [hdiag]
        calc (Q * Matrix.diagonal ![a₁, 1, a₃] * Qᵀ * σ).trace
            = (Q * (Matrix.diagonal ![a₁, 1, a₃] * Qᵀ * σ)).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal ![a₁, 1, a₃] * (Qᵀ * σ * Q)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = a₁ * τ 0 0 + τ 1 1 + a₃ * τ 2 2 := by
              simp [τ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three]
      rw [htr]
      have h0 : a₁ * τ 0 0 ≤ a₁ * (K_p φ * lam3) := mul_le_mul_of_nonneg_left (hdiag_le 0) ha₁_pos.le
      have h1 : τ 1 1 ≤ K_p φ * lam3 := hdiag_le 1
      have h2 : a₃ * τ 2 2 ≤ a₃ * lam3 := mul_le_mul_of_nonpos_left (hdiag_ge 2) ha₃_neg.le
      have htot : a₁ * τ 0 0 + τ 1 1 + a₃ * τ 2 2 ≤ (K_p φ * (1 + a₁) + a₃) * lam3 := by linarith
      exact le_trans htot (mul_nonpos_of_nonpos_of_nonneg hcond hlam3_nn)
  rw [htr_equiv]
  have hdiv_pos : 0 < K_p φ + 1 := by linarith
  have halg : K_p φ * (1 + a₁) + a₃ =
      (K_p φ + 1) * (Real.sin φ * Δ - (K - (1 + Real.sin φ / 2))) := by
    have hKsub : (K_p φ + 1) * Real.sin φ = K_p φ - 1 := by
      rw [← K_p_sub_one_div_add_one hφ, mul_div_cancel₀ _ hdiv_pos.ne']
    have hK3 : (K_p φ + 1) * (1 + Real.sin φ / 2) = (3 * K_p φ + 1) / 2 := by
      rw [← three_K_p_add_one_div hφ]
      have h2 : 2 * (K_p φ + 1) ≠ 0 := by linarith
      field_simp [h2]
    dsimp [a₁, a₃]
    linear_combination -Δ * hKsub - hK3
  rw [halg]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

/-- Direct spectral criterion for `A_mat K ξ` (lower bound):
`∀ σ ∈ C_MC(φ, 0), 0 ≤ Tr(A(K, ξ) σ)` iff `sin φ * √((K + 1/2)² + ξ²) ≤ (1 - sin φ / 2) - K`. -/
theorem A_mat_lower_iff {φ K ξ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hK : 0 < K) :
    (∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A_mat K ξ * σ).trace) ↔
      Real.sin φ * Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2) ≤ (1 - Real.sin φ / 2) - K := by
  set Δ : ℝ := Real.sqrt ((K + 1 / 2) ^ 2 + ξ ^ 2)
  set a₁ : ℝ := (1 - 2 * K) / 2 + Δ
  set a₃ : ℝ := (1 - 2 * K) / 2 - Δ
  obtain ⟨ha₁_pos, ha₃_neg, Q, hQtQ, hdiag⟩ := A_mat_spectral_diag (ξ := ξ) hK
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hKp_pos := K_p_pos hφ
  have hKp_gt := K_p_gt_one hφ
  have htr_equiv :
      (∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A_mat K ξ * σ).trace) ↔
        0 ≤ (1 + a₁) + K_p φ * a₃ := by
    constructor
    · intro hall
      set D : Mat3 := Matrix.diagonal ![1, 1, K_p φ]
      set σ : Mat3 := Q * D * Qᵀ
      have hD_mem : InMohrCoulombZero φ D := by
        set U1 : Matrix.unitaryGroup (Fin 3) ℝ := 1
        have h1 := conj_diagonal_mem_mc hφ U1 ![1, 1, K_p φ]
          (fun i => by fin_cases i <;> simp [hKp_gt.le])
          (fun i => by fin_cases i <;> simp [hKp_gt.le])
        simpa [U1, D] using h1
      have hσ_mem : InMohrCoulombZero φ σ := by
        have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa using hQQt
        simpa [σ, Matrix.transpose_transpose] using mc_zero_conj_orthogonal hφ hD_mem hQt
      have hge := hall σ hσ_mem
      have htr : (A_mat K ξ * σ).trace = (1 + a₁) + K_p φ * a₃ := by
        rw [hdiag]
        calc (Q * Matrix.diagonal ![a₁, 1, a₃] * Qᵀ * (Q * D * Qᵀ)).trace
            = (Q * (Matrix.diagonal ![a₁, 1, a₃] * (Qᵀ * Q) * D * Qᵀ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Q * (Matrix.diagonal ![a₁, 1, a₃] * D * Qᵀ)).trace := by rw [hQtQ, Matrix.mul_one]
          _ = (Matrix.diagonal ![a₁, 1, a₃] * D * (Qᵀ * Q)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal ![a₁, 1, a₃] * D).trace := by rw [hQtQ, Matrix.mul_one]
          _ = (1 + a₁) + K_p φ * a₃ := by
              simp [D, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
              ring
      linarith
    · intro hcond σ hσ
      set τ : Mat3 := Qᵀ * σ * Q
      have hτ_mem : InMohrCoulombZero φ τ := mc_zero_conj_orthogonal hφ hσ hQtQ
      rcases hτ_mem with ⟨hτh, hτnn, hτrat⟩
      obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hτh.eigenvalues
      set lam3 := Finset.univ.inf' Finset.univ_nonempty hτh.eigenvalues
      have hlam3_eq : lam3 = hτh.eigenvalues i₃ := hi₃
      have hlam3_nn : 0 ≤ lam3 := by rw [hlam3_eq]; exact hτnn i₃
      have hdiag_ge : ∀ i : Fin 3, lam3 ≤ τ i i := fun i => by
        have hei : vec3NormSq (Pi.single i 1 : Vec3) = 1 := by
          fin_cases i <;> simp [vec3NormSq, dotProduct, Fin.sum_univ_three]
        have hns : normalStress τ (Pi.single i 1) = τ i i := by
          fin_cases i <;> simp [normalStress, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        rw [← hns]
        exact normalStress_ge_min_eig hτh hei (fun j => Finset.inf'_le hτh.eigenvalues (Finset.mem_univ j))
      have hdiag_le : ∀ i : Fin 3, τ i i ≤ K_p φ * lam3 := fun i => by
        have hei : vec3NormSq (Pi.single i 1 : Vec3) = 1 := by
          fin_cases i <;> simp [vec3NormSq, dotProduct, Fin.sum_univ_three]
        have hns : normalStress τ (Pi.single i 1) = τ i i := by
          fin_cases i <;> simp [normalStress, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        rw [← hns]
        exact normalStress_le_max_eig hτh hei (fun j => by rw [hlam3_eq]; exact hτrat j i₃)
      have htr : (A_mat K ξ * σ).trace = a₁ * τ 0 0 + τ 1 1 + a₃ * τ 2 2 := by
        rw [hdiag]
        calc (Q * Matrix.diagonal ![a₁, 1, a₃] * Qᵀ * σ).trace
            = (Q * (Matrix.diagonal ![a₁, 1, a₃] * Qᵀ * σ)).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal ![a₁, 1, a₃] * (Qᵀ * σ * Q)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = a₁ * τ 0 0 + τ 1 1 + a₃ * τ 2 2 := by
              simp [τ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three]
      rw [htr]
      have h0 : a₁ * lam3 ≤ a₁ * τ 0 0 := mul_le_mul_of_nonneg_left (hdiag_ge 0) ha₁_pos.le
      have h1 : lam3 ≤ τ 1 1 := hdiag_ge 1
      have h2 : a₃ * (K_p φ * lam3) ≤ a₃ * τ 2 2 := mul_le_mul_of_nonpos_left (hdiag_le 2) ha₃_neg.le
      have htot : ((1 + a₁) + K_p φ * a₃) * lam3 ≤ a₁ * τ 0 0 + τ 1 1 + a₃ * τ 2 2 := by linarith
      exact le_trans (mul_nonneg hcond hlam3_nn) htot
  rw [htr_equiv]
  have hdiv_pos : 0 < K_p φ + 1 := by linarith
  have halg : (1 + a₁) + K_p φ * a₃ =
      (K_p φ + 1) * (((1 - Real.sin φ / 2) - K) - Real.sin φ * Δ) := by
    have hKsub : (K_p φ + 1) * Real.sin φ = K_p φ - 1 := by
      rw [← K_p_sub_one_div_add_one hφ, mul_div_cancel₀ _ hdiv_pos.ne']
    have hK3 : (K_p φ + 1) * (1 - Real.sin φ / 2) = (K_p φ + 3) / 2 := by
      rw [← K_p_add_three_div hφ]
      have h2 : 2 * (K_p φ + 1) ≠ 0 := by linarith
      field_simp [h2]
    dsimp [a₁, a₃]
    linear_combination -hK3 + Δ * hKsub
  rw [halg]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

/-! ## Lemma 3: Closed-Form Thresholds `K_+(φ, η)` and `K_-(φ, η)` -/

lemma K_plus_gt_threshold {φ η : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hη0 : 0 ≤ η)
    (hη : η < 1 / Real.tan φ) : 1 + Real.sin φ / 2 < K_plus φ η := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have htan := tan_pos_of_mem_Ioo hφ
  have hden_pos : 0 < Real.cos φ ^ 2 - η ^ 2 * Real.sin φ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, one_div_div] at hη
    have h1 : η * Real.sin φ < Real.cos φ := (lt_div_iff₀ hs).mp hη
    nlinarith [mul_nonneg hη0 hs.le]
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  unfold K_plus
  rw [lt_div_iff₀ (by linarith)]
  have hrad_ge : 3 + Real.sin φ ≤ Real.sqrt ((3 + Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 + Real.sin φ)) := by
    calc 3 + Real.sin φ = Real.sqrt ((3 + Real.sin φ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((3 + Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 + Real.sin φ)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])
  have hsr : Real.sin φ * (3 + Real.sin φ) ≤
      Real.sin φ * Real.sqrt ((3 + Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 + Real.sin φ)) :=
    mul_le_mul_of_nonneg_left hrad_ge hs.le
  nlinarith [hcsq, hsr, sq_nonneg (η * Real.sin φ)]

private lemma quad_upper_root_step {s c η K : ℝ}
    (hs : 0 < s) (_hs1 : s < 1) (hcsq : c ^ 2 = 1 - s ^ 2) (_hη0 : 0 ≤ η) (hK : 0 < K)
    (hineq : s * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ K - (1 + s / 2)) :
    0 < c ^ 2 - η ^ 2 * s ^ 2 ∧
    (2 + s + s ^ 2 + s * Real.sqrt ((3 + s) ^ 2 + 4 * η ^ 2 * (1 + s))) /
      (2 * (c ^ 2 - η ^ 2 * s ^ 2)) ≤ K := by
  let a := c ^ 2 - η ^ 2 * s ^ 2
  let b := 2 + s + s ^ 2
  let D := (3 + s) ^ 2 + 4 * η ^ 2 * (1 + s)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hdisc : b ^ 2 - 4 * a * (1 + s) = s ^ 2 * D := by dsimp [a, b, D]; rw [hcsq]; ring
  have hquad_id : (K - (1 + s / 2)) ^ 2 - s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) =
      a * K ^ 2 - b * K + (1 + s) := by dsimp [a, b]; rw [hcsq]; ring
  have hK_gt : 1 + s / 2 < K := by
    have hrad_pos : 0 < Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hm : 0 < s * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := mul_pos hs hrad_pos
    linarith
  have hsq : s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ (K - (1 + s / 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hineq 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hq_nn : 0 ≤ a * K ^ 2 - b * K + (1 + s) := by linarith [hquad_id]
  have ha_pos : 0 < a := by
    have hrem : 0 < b * K - (1 + s) := by
      have hb_ge : 2 + s < b := by dsimp [b]; nlinarith only [sq_pos_of_pos hs]
      have hK_gt1 : 1 < K := by linarith
      nlinarith only [hb_ge, hK_gt1, hs]
    have haK2 : 0 < a * K ^ 2 := by linarith
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
    nlinarith only [haK2, hK2]
  refine ⟨ha_pos, ?_⟩
  set R : ℝ := Real.sqrt D
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hD_pos
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hcomp : (s * R) ^ 2 ≤ (2 * a * K - b) ^ 2 := by
    have h1 : (2 * a * K - b) ^ 2 - (s * R) ^ 2 = 4 * a * (a * K ^ 2 - b * K + (1 + s)) := by
      linear_combination hdisc - s ^ 2 * hR_sq
    nlinarith only [h1, ha_pos, hq_nn]
  have hq_mid : a * (1 + s / 2) ^ 2 - b * (1 + s / 2) + (1 + s) < 0 := by
    have hsub : -(s ^ 2 * ((1 + s / 2 + 1 / 2) ^ 2 + (η * (1 + s / 2)) ^ 2)) =
        a * (1 + s / 2) ^ 2 - b * (1 + s / 2) + (1 + s) := by dsimp [a, b]; rw [hcsq]; ring
    have hterm : 0 < s ^ 2 * ((1 + s / 2 + 1 / 2) ^ 2 + (η * (1 + s / 2)) ^ 2) := by positivity
    linarith
  have hdiff_mid : (2 * a * (1 + s / 2) - b) ^ 2 < (s * R) ^ 2 := by
    have h1 : (2 * a * (1 + s / 2) - b) ^ 2 - (s * R) ^ 2 =
        4 * a * (a * (1 + s / 2) ^ 2 - b * (1 + s / 2) + (1 + s)) := by
      linear_combination hdisc - s ^ 2 * hR_sq
    nlinarith only [h1, ha_pos, hq_mid]
  have hsr_pos : 0 < s * R := mul_pos hs hR_pos
  have hlow : b - s * R < 2 * a * (1 + s / 2) := by
    nlinarith only [hdiff_mid, hsr_pos]
  have h2aK : b - s * R < 2 * a * K := by nlinarith only [hlow, ha_pos, hK_gt]
  have hge_pos : s * R ≤ 2 * a * K - b := by
    nlinarith only [hcomp, h2aK, hsr_pos]
  show (b + s * R) / (2 * a) ≤ K
  rw [div_le_iff₀ (show 0 < 2 * a by linarith)]
  linarith

private lemma quad_upper_root_conv {s c η K : ℝ}
    (hs : 0 < s) (hcsq : c ^ 2 = 1 - s ^ 2) (ha_pos : 0 < c ^ 2 - η ^ 2 * s ^ 2)
    (hK_gt : 1 + s / 2 < K)
    (hK_ge : (2 + s + s ^ 2 + s * Real.sqrt ((3 + s) ^ 2 + 4 * η ^ 2 * (1 + s))) /
      (2 * (c ^ 2 - η ^ 2 * s ^ 2)) ≤ K) :
    s * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ K - (1 + s / 2) := by
  let a := c ^ 2 - η ^ 2 * s ^ 2
  let b := 2 + s + s ^ 2
  let D := (3 + s) ^ 2 + 4 * η ^ 2 * (1 + s)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set R : ℝ := Real.sqrt D
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hdisc : b ^ 2 - 4 * a * (1 + s) = s ^ 2 * D := by dsimp [a, b, D]; rw [hcsq]; ring
  have hquad_id : (K - (1 + s / 2)) ^ 2 - s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) =
      a * K ^ 2 - b * K + (1 + s) := by dsimp [a, b]; rw [hcsq]; ring
  have h2aK : b + s * R ≤ 2 * a * K := by
    have h := (div_le_iff₀ (show 0 < 2 * a by linarith)).mp hK_ge
    dsimp [a, b, R] at *
    linarith
  have hsr_nn : 0 ≤ s * R := mul_nonneg hs.le hR_nn
  have hsq1 : (s * R) ^ 2 ≤ (2 * a * K - b) ^ 2 := by nlinarith only [h2aK, hsr_nn]
  have hq_nn : 0 ≤ a * K ^ 2 - b * K + (1 + s) := by
    have h1 : (2 * a * K - b) ^ 2 - (s * R) ^ 2 = 4 * a * (a * K ^ 2 - b * K + (1 + s)) := by
      linear_combination hdisc - s ^ 2 * hR_sq
    nlinarith only [h1, hsq1, ha_pos]
  set Qr : ℝ := Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2)
  have hQr_sq : Qr ^ 2 = (K + 1 / 2) ^ 2 + (η * K) ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (s * Qr) ^ 2 ≤ (K - (1 + s / 2)) ^ 2 := by
    have h1 : (s * Qr) ^ 2 = s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := by
      linear_combination s ^ 2 * hQr_sq
    linarith [hquad_id]
  have hlhs_nn : 0 ≤ s * Qr := mul_nonneg hs.le (Real.sqrt_nonneg _)
  nlinarith only [hsq, hlhs_nn, hK_gt]

lemma K_plus_pos {φ η : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hη0 : 0 ≤ η)
    (hη : η < 1 / Real.tan φ) : 0 < K_plus φ η := by
  have hs := sin_pos_of_mem_Ioo hφ
  linarith [K_plus_gt_threshold hφ hη0 hη]

/-- **Lemma 3(1) (Upper Threshold `K_+(φ, η)`).**
For `φ ∈ (0, π/2)`, `η ≥ 0`, and `K > 0`:
`∀ |ξ| ≤ η K, ∀ σ ∈ C_MC(φ, 0), Tr(A(K, ξ) σ) ≤ 0` if and only if
`η < cot φ` and `K ≥ K_+(φ, η)`. -/
theorem lemma_3_upper {φ η K : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hη0 : 0 ≤ η) (hK : 0 < K) :
    (∀ ξ : ℝ, |ξ| ≤ η * K → ∀ σ : Mat3, InMohrCoulombZero φ σ → (A_mat K ξ * σ).trace ≤ 0) ↔
      η < 1 / Real.tan φ ∧ K_plus φ η ≤ K := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hworst :
      (∀ ξ : ℝ, |ξ| ≤ η * K → ∀ σ : Mat3, InMohrCoulombZero φ σ → (A_mat K ξ * σ).trace ≤ 0) ↔
        Real.sin φ * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ K - (1 + Real.sin φ / 2) := by
    constructor
    · intro h
      exact (A_mat_upper_iff hφ hK).mp (h (η * K) (by rw [abs_of_nonneg (mul_nonneg hη0 hK.le)]))
    · intro h ξ hξ
      rw [A_mat_upper_iff hφ hK]
      have hξ_sq : ξ ^ 2 ≤ (η * K) ^ 2 := by
        rw [← sq_abs ξ]
        exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
      have hle := Real.sqrt_le_sqrt (show (K + 1 / 2) ^ 2 + ξ ^ 2 ≤ (K + 1 / 2) ^ 2 + (η * K) ^ 2 by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hle hs.le) h
  rw [hworst]
  constructor
  · intro hineq
    obtain ⟨ha_pos, hK_ge⟩ := quad_upper_root_step hs hs1 hcsq hη0 hK hineq
    have hη_lt : η < 1 / Real.tan φ := by
      rw [Real.tan_eq_sin_div_cos, one_div_div, lt_div_iff₀ hs]
      have h1 : (η * Real.sin φ) ^ 2 < Real.cos φ ^ 2 := by nlinarith
      nlinarith [mul_nonneg hη0 hs.le]
    exact ⟨hη_lt, hK_ge⟩
  · rintro ⟨hη_lt, hK_ge⟩
    have ha_pos : 0 < Real.cos φ ^ 2 - η ^ 2 * Real.sin φ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, one_div_div, lt_div_iff₀ hs] at hη_lt
      nlinarith [mul_nonneg hη0 hs.le]
    have hK_gt : 1 + Real.sin φ / 2 < K := lt_of_lt_of_le (K_plus_gt_threshold hφ hη0 hη_lt) hK_ge
    exact quad_upper_root_conv hs hcsq ha_pos hK_gt hK_ge

lemma K_minus_pos {φ η : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : 0 < K_minus φ η := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  unfold K_minus
  apply div_pos (by linarith)
  have h1 : 0 < 2 - Real.sin φ + Real.sin φ ^ 2 := by nlinarith
  have h2 : 0 ≤ Real.sin φ * Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)) := by
    positivity
  linarith

lemma K_minus_lt_threshold {φ η : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    K_minus φ η < 1 - Real.sin φ / 2 := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  unfold K_minus
  have hrad_ge : 3 - Real.sin φ ≤ Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)) := by
    calc 3 - Real.sin φ = Real.sqrt ((3 - Real.sin φ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])
  have hden_pos : 0 < 2 - Real.sin φ + Real.sin φ ^ 2 +
      Real.sin φ * Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)) := by
    nlinarith
  have hsr : Real.sin φ * (3 - Real.sin φ) ≤
      Real.sin φ * Real.sqrt ((3 - Real.sin φ) ^ 2 + 4 * η ^ 2 * (1 - Real.sin φ)) :=
    mul_le_mul_of_nonneg_left hrad_ge hs.le
  rw [div_lt_iff₀ hden_pos]
  nlinarith [hsr]

private lemma quad_lower_iff {s c η K : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hcsq : c ^ 2 = 1 - s ^ 2) (hK : 0 < K) :
    s * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ (1 - s / 2) - K ↔
      K ≤ 2 * (1 - s) / (2 - s + s ^ 2 + s * Real.sqrt ((3 - s) ^ 2 + 4 * η ^ 2 * (1 - s))) := by
  let a := c ^ 2 - η ^ 2 * s ^ 2
  let b := 2 - s + s ^ 2
  let D := (3 - s) ^ 2 + 4 * η ^ 2 * (1 - s)
  have hD_pos : 0 < D := by dsimp [D]; nlinarith only [hs1, sq_nonneg η]
  set R : ℝ := Real.sqrt D
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hD_pos
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hdisc : b ^ 2 - 4 * a * (1 - s) = s ^ 2 * D := by dsimp [a, b, D]; rw [hcsq]; ring
  have hquad_id : ((1 - s / 2) - K) ^ 2 - s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) =
      a * K ^ 2 - b * K + (1 - s) := by dsimp [a, b]; rw [hcsq]; ring
  let den := b + s * R
  have hden_pos : 0 < den := by
    have hb_pos : 0 < b := by dsimp [b]; nlinarith only [hs, hs1, sq_nonneg s]
    have hsr : 0 < s * R := mul_pos hs hR_pos
    dsimp [den]; linarith
  have hden_sq : den * (den - 2 * b) = -4 * a * (1 - s) := by
    have h1 : den * (den - 2 * b) = (s * R) ^ 2 - b ^ 2 := by dsimp [den]; ring
    linear_combination h1 + s ^ 2 * hR_sq - hdisc
  have hfactor : (a * K ^ 2 - b * K + (1 - s)) * den =
      (2 * (1 - s) - den * K) * (den / 2 - a * K) := by
    linear_combination (K / 2) * hden_sq
  have hrad_ge : 3 - s ≤ R := by
    calc 3 - s = Real.sqrt ((3 - s) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ R := Real.sqrt_le_sqrt (by dsimp [D]; nlinarith only [hs1, sq_nonneg η])
  have hsr_ge : s * (3 - s) ≤ s * R := mul_le_mul_of_nonneg_left hrad_ge hs.le
  have hden_ge : 2 + 2 * s ≤ den := by dsimp [den, b]; linarith
  have hother_K : K < 1 - s / 2 → 0 < den / 2 - a * K := by
    intro hx
    have ha_le : a ≤ 1 - s ^ 2 := by dsimp [a]; rw [hcsq]; nlinarith only [sq_nonneg (η * s)]
    by_cases ha0 : 0 ≤ a
    · have h1 : a * K ≤ a * (1 - s / 2) := mul_le_mul_of_nonneg_left hx.le ha0
      have h2 : a * (1 - s / 2) ≤ (1 - s ^ 2) * (1 - s / 2) :=
        mul_le_mul_of_nonneg_right ha_le (by linarith)
      have h3 : (1 - s ^ 2) * (1 - s / 2) < 1 + s := by nlinarith only [hs, hs1, sq_nonneg s]
      linarith
    · have hneg : a * K < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge ha0) hK
      linarith
  set Qr : ℝ := Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2)
  have hQr_pos : 0 < Qr := Real.sqrt_pos.mpr (by positivity)
  have hQr_sq : Qr ^ 2 = (K + 1 / 2) ^ 2 + (η * K) ^ 2 := Real.sq_sqrt (by positivity)
  change s * Qr ≤ (1 - s / 2) - K ↔ K ≤ 2 * (1 - s) / den
  constructor
  · intro hineq
    have hK_lt : K < 1 - s / 2 := by
      have hm : 0 < s * Qr := mul_pos hs hQr_pos
      linarith
    have hsq : s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ ((1 - s / 2) - K) ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hs.le hQr_pos.le) hineq 2
      have h2 : (s * Qr) ^ 2 = s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := by
        linear_combination s ^ 2 * hQr_sq
      linarith
    have hq_nn : 0 ≤ a * K ^ 2 - b * K + (1 - s) := by linarith [hquad_id]
    have hprod_nn : 0 ≤ (2 * (1 - s) - den * K) * (den / 2 - a * K) := by
      rw [← hfactor]; exact mul_nonneg hq_nn hden_pos.le
    have hoth := hother_K hK_lt
    have h2 : 0 ≤ 2 * (1 - s) - den * K := by nlinarith only [hprod_nn, hoth]
    rw [le_div_iff₀ hden_pos]
    linarith
  · intro hK_le
    have h2 : 0 ≤ 2 * (1 - s) - den * K := by
      have h := (le_div_iff₀ hden_pos).mp hK_le
      linarith
    have hK_lt : K < 1 - s / 2 := by
      have h3 : 2 * (1 - s) < (1 - s / 2) * den := by nlinarith only [hs, hs1, hden_ge]
      nlinarith only [h2, h3, hden_pos]
    have hoth := hother_K hK_lt
    have hq_nn : 0 ≤ a * K ^ 2 - b * K + (1 - s) := by
      have hprod_nn : 0 ≤ (a * K ^ 2 - b * K + (1 - s)) * den := by
        rw [hfactor]; exact mul_nonneg h2 hoth.le
      nlinarith only [hprod_nn, hden_pos]
    have hsq : (s * Qr) ^ 2 ≤ ((1 - s / 2) - K) ^ 2 := by
      have h1 : (s * Qr) ^ 2 = s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := by
        linear_combination s ^ 2 * hQr_sq
      linarith [hquad_id]
    have hlhs_nn : 0 ≤ s * Qr := mul_nonneg hs.le hQr_pos.le
    nlinarith only [hsq, hlhs_nn, hK_lt]

/-- **Lemma 3(2) (Lower Threshold `K_-(φ, η)`).**
For ALL `φ ∈ (0, π/2)`, ALL `η ≥ 0`, and `K > 0`:
`∀ |ξ| ≤ η K, ∀ σ ∈ C_MC(φ, 0), 0 ≤ Tr(A(K, ξ) σ)` if and only if `K ≤ K_-(φ, η)`. -/
theorem lemma_3_lower {φ η K : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hη0 : 0 ≤ η) (hK : 0 < K) :
    (∀ ξ : ℝ, |ξ| ≤ η * K → ∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A_mat K ξ * σ).trace) ↔
      K ≤ K_minus φ η := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hworst :
      (∀ ξ : ℝ, |ξ| ≤ η * K → ∀ σ : Mat3, InMohrCoulombZero φ σ → 0 ≤ (A_mat K ξ * σ).trace) ↔
        Real.sin φ * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ (1 - Real.sin φ / 2) - K := by
    constructor
    · intro h
      exact (A_mat_lower_iff hφ hK).mp (h (η * K) (by rw [abs_of_nonneg (mul_nonneg hη0 hK.le)]))
    · intro h ξ hξ
      rw [A_mat_lower_iff hφ hK]
      have hξ_sq : ξ ^ 2 ≤ (η * K) ^ 2 := by
        rw [← sq_abs ξ]
        exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
      have hle := Real.sqrt_le_sqrt (show (K + 1 / 2) ^ 2 + ξ ^ 2 ≤ (K + 1 / 2) ^ 2 + (η * K) ^ 2 by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hle hs.le) h
  rw [hworst]
  exact quad_lower_iff hs hs1 hcsq hK

/-! ## Lemma 3(3): Exact Limits and Monotonicity -/

/-- Exact Rankine limit `K_+(φ, 0) = K_p(φ)`. -/
theorem K_plus_zero {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : K_plus φ 0 = K_p φ := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hcsq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  unfold K_plus K_p
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, sub_zero]
  rw [Real.sqrt_sq (by linarith)]
  have h1 : (1 : ℝ) - Real.sin φ ≠ 0 := by linarith
  have h2 : Real.cos φ ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  rw [hcsq]; ring

/-- Exact Rankine limit `K_-(φ, 0) = K_a(φ)`. -/
theorem K_minus_zero {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) : K_minus φ 0 = K_a φ := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  unfold K_minus K_a
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero]
  rw [Real.sqrt_sq (by linarith)]
  have h1 : (1 : ℝ) + Real.sin φ ≠ 0 := by linarith
  have h2 : 2 - Real.sin φ + Real.sin φ ^ 2 + Real.sin φ * (3 - Real.sin φ) = 2 * (1 + Real.sin φ) := by
    ring
  rw [h2]; field_simp [h1]

/-- `η ↦ η K_-(φ, η)` is strictly increasing on `(0, ∞)`. -/
theorem mul_K_minus_strictMono_eta {φ η₁ η₂ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hη₁ : 0 < η₁) (hlt : η₁ < η₂) :
    η₁ * K_minus φ η₁ < η₂ * K_minus φ η₂ := by
  have hs := sin_pos_of_mem_Ioo hφ
  have hs1 := sin_lt_one_of_mem_Ioo hφ
  have hη₂ : 0 < η₂ := lt_trans hη₁ hlt
  unfold K_minus
  set s := Real.sin φ
  set r1 := Real.sqrt ((3 - s) ^ 2 + 4 * η₁ ^ 2 * (1 - s))
  set r2 := Real.sqrt ((3 - s) ^ 2 + 4 * η₂ ^ 2 * (1 - s))
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg η₁])
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg η₂])
  have hd1 : 0 < 2 - s + s ^ 2 + s * r1 := by nlinarith
  have hd2 : 0 < 2 - s + s ^ 2 + s * r2 := by nlinarith
  rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hd1 hd2]
  have hkey : η₁ * r2 < η₂ * r1 := by
    have hsq : (η₁ * r2) ^ 2 < (η₂ * r1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg η₂]),
        Real.sq_sqrt (by nlinarith [sq_nonneg η₁])]
      have hid : η₂ ^ 2 * ((3 - s) ^ 2 + 4 * η₁ ^ 2 * (1 - s)) -
          η₁ ^ 2 * ((3 - s) ^ 2 + 4 * η₂ ^ 2 * (1 - s)) =
          (η₂ - η₁) * (η₂ + η₁) * (3 - s) ^ 2 := by ring
      have hpos : 0 < (η₂ - η₁) * (η₂ + η₁) * (3 - s) ^ 2 := by
        have h1 : 0 < η₂ - η₁ := by linarith
        have h2 : 0 < η₂ + η₁ := by linarith
        have h3 : 0 < (3 - s) ^ 2 := by nlinarith
        positivity
      linarith
    nlinarith [mul_pos hη₁ hr2_pos, mul_pos hη₂ hr1_pos]
  have h2s : 0 < 2 - s + s ^ 2 := by nlinarith
  have h1 : η₁ * (2 - s + s ^ 2) < η₂ * (2 - s + s ^ 2) := mul_lt_mul_of_pos_right hlt h2s
  have h2 : s * (η₁ * r2) < s * (η₂ * r1) := mul_lt_mul_of_pos_left hkey hs
  have h3 : 0 < 2 * (1 - s) := by linarith
  nlinarith

/-- `φ ↦ η K_-(φ, η)` is strictly decreasing on `(0, π/2)` for every `η > 0`. -/
theorem mul_K_minus_strictAnti_phi {φ₁ φ₂ η : ℝ}
    (hφ₁ : 0 < φ₁ ∧ φ₁ < Real.pi / 2) (hφ₂ : 0 < φ₂ ∧ φ₂ < Real.pi / 2)
    (hlt : φ₁ < φ₂) (hη : 0 < η) :
    η * K_minus φ₂ η < η * K_minus φ₁ η := by
  apply mul_lt_mul_of_pos_left _ hη
  have hs1 := sin_pos_of_mem_Ioo hφ₁
  have hs1' := sin_lt_one_of_mem_Ioo hφ₁
  have hs2 := sin_pos_of_mem_Ioo hφ₂
  have hs2' := sin_lt_one_of_mem_Ioo hφ₂
  have hsin_lt : Real.sin φ₁ < Real.sin φ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ₂.2.le hlt
  -- Equivalent to K_minus φ₂ η < K_minus φ₁ η:
  -- Note by Lemma 3(2): at K = K_minus φ₂ η, sin φ₂ √((K+1/2)² + (ηK)²) = (1 - sin φ₂/2) - K.
  -- Since sin φ₁ < sin φ₂, at the same K we have sin φ₁ √(...) < (1 - sin φ₁/2) - K!
  -- Wait: that immediately gives K_minus φ₂ η < K_minus φ₁ η in 5 lines!!
  set K := K_minus φ₂ η
  have hK_pos : 0 < K := K_minus_pos hφ₂
  have hK_lt2 : K < 1 - Real.sin φ₂ / 2 := K_minus_lt_threshold hφ₂
  have hle2 : Real.sin φ₂ * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) ≤ (1 - Real.sin φ₂ / 2) - K := by
    have h := (lemma_3_lower hφ₂ hη.le hK_pos).mpr le_rfl
    exact (A_mat_lower_iff hφ₂ hK_pos).mp (h (η * K) (by rw [abs_of_nonneg (mul_nonneg hη.le hK_pos.le)]))
  have hrad_pos : 0 < Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hstrict1 : Real.sin φ₁ * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) < (1 - Real.sin φ₁ / 2) - K := by
    nlinarith
  have hle1 : K ≤ K_minus φ₁ η := by
    rw [← lemma_3_lower hφ₁ hη.le hK_pos]
    intro ξ hξ
    rw [A_mat_lower_iff hφ₁ hK_pos]
    have hξ_sq : ξ ^ 2 ≤ (η * K) ^ 2 := by
      rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
    have hsqle := Real.sqrt_le_sqrt (show (K + 1 / 2) ^ 2 + ξ ^ 2 ≤ (K + 1 / 2) ^ 2 + (η * K) ^ 2 by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left hsqle hs1.le) hstrict1.le
  -- Show strict inequality K ≠ K_minus φ₁ η (otherwise equality holds in unsquared equation)
  refine lt_of_le_of_ne hle1 ?_
  intro heq
  -- At K = K_minus φ₁ η, (a K^2 - b K + (1-s₁)) = 0, so sin φ₁ √(...) = (1 - s₁/2) - K!
  have hrad_eq : Real.sin φ₁ * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) = (1 - Real.sin φ₁ / 2) - K := by
    set s := Real.sin φ₁
    set D := (3 - s) ^ 2 + 4 * η ^ 2 * (1 - s)
    set den := 2 - s + s ^ 2 + s * Real.sqrt D
    have hD_pos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg η]
    have hden_pos : 0 < den := by
      dsimp [den]; have := mul_pos hs1 (Real.sqrt_pos.mpr hD_pos); nlinarith
    have hK_eq : K = 2 * (1 - s) / den := by rw [heq]; rfl
    have hdenK : den * K = 2 * (1 - s) := by rw [hK_eq]; field_simp [hden_pos.ne']
    have hcsq : Real.cos φ₁ ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ₁]
    set a := Real.cos φ₁ ^ 2 - η ^ 2 * s ^ 2
    set b := 2 - s + s ^ 2
    have hdisc : b ^ 2 - 4 * a * (1 - s) = s ^ 2 * D := by dsimp [a, b, D]; rw [hcsq]; ring
    have hden_sq : den * (den - 2 * b) = -4 * a * (1 - s) := by
      have h1 : den - 2 * b = s * Real.sqrt D - b := by dsimp [den, b]; ring
      rw [h1]
      have h2 : den * (s * Real.sqrt D - b) = (s * Real.sqrt D) ^ 2 - b ^ 2 := by
        dsimp [den, b]; ring
      rw [h2, mul_pow, Real.sq_sqrt hD_pos.le]; linarith [hdisc]
    have hq0 : a * K ^ 2 - b * K + (1 - s) = 0 := by
      have hprod : (a * K ^ 2 - b * K + (1 - s)) * den = 0 := by
        linear_combination (K / 2) * hden_sq - (den / 2 - a * K) * hdenK
      exact (mul_eq_zero.mp hprod).resolve_right hden_pos.ne'
    have hsq_eq : (s * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2)) ^ 2 = ((1 - s / 2) - K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : ((1 - s / 2) - K) ^ 2 - s ^ 2 * ((K + 1 / 2) ^ 2 + (η * K) ^ 2) =
          a * K ^ 2 - b * K + (1 - s) := by dsimp [a, b]; rw [hcsq]; ring
      linarith
    have h1 : 0 ≤ s * Real.sqrt ((K + 1 / 2) ^ 2 + (η * K) ^ 2) := by positivity
    have h2 : 0 ≤ (1 - s / 2) - K := by linarith
    nlinarith
  linarith

/-! ## Horizontal Virial Pointwise Rotation Helpers (Theorems 1A, 2A, 2B, 3) -/

private def rotXY (u0 u1 : ℝ) : Mat3 :=
  Matrix.of fun i j : Fin 3 =>
    match i, j with
    | 0, 0 => u0
    | 0, 1 => -u1
    | 1, 0 => u1
    | 1, 1 => u0
    | 2, 2 => 1
    | _, _ => 0

private lemma rotXY_orth (u0 u1 : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (rotXY u0 u1)ᵀ * rotXY u0 u1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXY, Matrix.mul_apply, Function.swap, Fin.sum_univ_three] <;>
    first | (ring; done) | linear_combination hu

private lemma A_mat_mul_rotXY_trace (u0 u1 K ξ : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1)
    {σ : Mat3} (hh : σ.IsHermitian) :
    (A_mat K ξ * ((rotXY u0 u1)ᵀ * σ * rotXY u0 u1)).trace =
      σ 0 0 + σ 1 1 + 2 * ξ * (u0 * σ 0 2 + u1 * σ 1 2) - 2 * K * σ 2 2 := by
  have hsym01 : σ 1 0 = σ 0 1 := by
    have := congr_fun (congr_fun hh.eq 0) 1; simpa using this
  have hsym02 : σ 2 0 = σ 0 2 := by
    have := congr_fun (congr_fun hh.eq 0) 2; simpa using this
  have hsym12 : σ 2 1 = σ 1 2 := by
    have := congr_fun (congr_fun hh.eq 1) 2; simpa using this
  set τ : Mat3 := (rotXY u0 u1)ᵀ * σ * rotXY u0 u1
  have hτ00 : τ 0 0 + τ 1 1 = σ 0 0 + σ 1 1 := by
    simp only [τ, rotXY, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, zero_mul, mul_zero, add_zero]
    rw [hsym01]
    linear_combination (σ 0 0 + σ 1 1) * hu
  have hτ22 : τ 2 2 = σ 2 2 := by
    simp [τ, rotXY, Matrix.mul_apply, Function.swap, Fin.sum_univ_three]
  have hτ02 : τ 0 2 = u0 * σ 0 2 + u1 * σ 1 2 := by
    simp [τ, rotXY, Matrix.mul_apply, Function.swap, Fin.sum_univ_three]
  have hτ20 : τ 2 0 = u0 * σ 0 2 + u1 * σ 1 2 := by
    simp [τ, rotXY, Matrix.mul_apply, Function.swap, Fin.sum_univ_three, hsym02, hsym12]
    ring
  have hA_tr : (A_mat K ξ * τ).trace =
      τ 0 0 + τ 1 1 + ξ * (τ 2 0 + τ 0 2) - 2 * K * τ 2 2 := by
    simp [A_mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [hA_tr, hτ00, hτ22, hτ02, hτ20]
  ring

/-- Pointwise rotation-invariant upper bound:
if `Tr(A(K, ξ) τ) ≤ 0` for all `|ξ| ≤ ξ_max` and `τ ∈ C_MC(φ, 0)`, then for any
`σ ∈ C_MC(φ, 0)` and any `p ∈ ℝ²`, `α₀ ∈ ℝ` with `|α₀| * |p| ≤ ξ_max`,
`σ_xx + σ_yy + 2 α₀ (p · σ_{⊥z}) - 2 K σ_zz ≤ 0`. -/
theorem horiz_virial_le_zero {φ K ξmax α₀ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hA : ∀ ξ : ℝ, |ξ| ≤ ξmax → ∀ τ : Mat3, InMohrCoulombZero φ τ → (A_mat K ξ * τ).trace ≤ 0)
    {σ : Mat3} (hσ : InMohrCoulombZero φ σ) {p : Vec2}
    (hp : |α₀| * vec2Norm p ≤ ξmax) :
    σ 0 0 + σ 1 1 + 2 * α₀ * dotProduct p (horizShear σ) - 2 * K * σ 2 2 ≤ 0 := by
  set r := vec2Norm p
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    dsimp [r, vec2Norm, vec2NormSq]
    rw [Real.sq_sqrt (by unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    simp [dotProduct, Fin.sum_univ_two, sq]
  set u0 : ℝ := if r = 0 then 1 else p 0 / r
  set u1 : ℝ := if r = 0 then 0 else p 1 / r
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    dsimp [u0, u1]; split_ifs with hr0
    · norm_num
    · field_simp [hr0]; linarith [hr_sq]
  have hp0 : p 0 = r * u0 := by
    dsimp [u0]; split_ifs with hr0
    · rw [hr0, zero_mul]
      have : p 0 ^ 2 + p 1 ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      nlinarith only [this, sq_nonneg (p 0), sq_nonneg (p 1)]
    · field_simp [hr0]
  have hp1 : p 1 = r * u1 := by
    dsimp [u1]; split_ifs with hr0
    · rw [hr0, zero_mul]
      have : p 0 ^ 2 + p 1 ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      nlinarith only [this, sq_nonneg (p 0), sq_nonneg (p 1)]
    · field_simp [hr0]
  have hQtQ := rotXY_orth u0 u1 hu_sq
  have hτ_mem : InMohrCoulombZero φ ((rotXY u0 u1)ᵀ * σ * rotXY u0 u1) :=
    mc_zero_conj_orthogonal hφ hσ hQtQ
  have hξ_bd : |α₀ * r| ≤ ξmax := by
    rw [abs_mul, abs_of_nonneg hr_nn]; exact hp
  have htr := hA (α₀ * r) hξ_bd _ hτ_mem
  rw [A_mat_mul_rotXY_trace u0 u1 K (α₀ * r) hu_sq hσ.1] at htr
  have hdot : dotProduct p (horizShear σ) = r * (u0 * σ 0 2 + u1 * σ 1 2) := by
    simp only [dotProduct, horizShear, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp0, hp1]; ring
  rw [hdot]; linarith

/-- Pointwise rotation-invariant lower bound (exact dual of `horiz_virial_le_zero`). -/
theorem horiz_virial_ge_zero {φ K ξmax α₀ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hA : ∀ ξ : ℝ, |ξ| ≤ ξmax → ∀ τ : Mat3, InMohrCoulombZero φ τ → 0 ≤ (A_mat K ξ * τ).trace)
    {σ : Mat3} (hσ : InMohrCoulombZero φ σ) {p : Vec2}
    (hp : |α₀| * vec2Norm p ≤ ξmax) :
    0 ≤ σ 0 0 + σ 1 1 + 2 * α₀ * dotProduct p (horizShear σ) - 2 * K * σ 2 2 := by
  set r := vec2Norm p
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    dsimp [r, vec2Norm, vec2NormSq]
    rw [Real.sq_sqrt (by unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    simp [dotProduct, Fin.sum_univ_two, sq]
  set u0 : ℝ := if r = 0 then 1 else p 0 / r
  set u1 : ℝ := if r = 0 then 0 else p 1 / r
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    dsimp [u0, u1]; split_ifs with hr0
    · norm_num
    · field_simp [hr0]; linarith [hr_sq]
  have hp0 : p 0 = r * u0 := by
    dsimp [u0]; split_ifs with hr0
    · rw [hr0, zero_mul]
      have : p 0 ^ 2 + p 1 ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      nlinarith only [this, sq_nonneg (p 0), sq_nonneg (p 1)]
    · field_simp [hr0]
  have hp1 : p 1 = r * u1 := by
    dsimp [u1]; split_ifs with hr0
    · rw [hr0, zero_mul]
      have : p 0 ^ 2 + p 1 ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      nlinarith only [this, sq_nonneg (p 0), sq_nonneg (p 1)]
    · field_simp [hr0]
  have hQtQ := rotXY_orth u0 u1 hu_sq
  have hτ_mem : InMohrCoulombZero φ ((rotXY u0 u1)ᵀ * σ * rotXY u0 u1) :=
    mc_zero_conj_orthogonal hφ hσ hQtQ
  have hξ_bd : |α₀ * r| ≤ ξmax := by
    rw [abs_mul, abs_of_nonneg hr_nn]; exact hp
  have htr := hA (α₀ * r) hξ_bd _ hτ_mem
  rw [A_mat_mul_rotXY_trace u0 u1 K (α₀ * r) hu_sq hσ.1] at htr
  have hdot : dotProduct p (horizShear σ) = r * (u0 * σ 0 2 + u1 * σ 1 2) := by
    simp only [dotProduct, horizShear, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp0, hp1]; ring
  rw [hdot]; linarith

end GranularArching
