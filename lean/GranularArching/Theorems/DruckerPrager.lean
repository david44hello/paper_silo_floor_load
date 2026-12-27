-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.WallAndBracket

/-!
# Theorem 5B: Exact Drucker--Prager Yield-Cone Unification

Proves **Theorem 5B** completely from Lean's three standard axioms with zero external inputs:
1. Exact eigenvalue bounds for cohesionless Drucker--Prager stress tensors (`dp_zero_eig_bounds`).
2. Lode-angle minimizer `t_* = s²` giving the exact sharp inclusion
   `C_DP(α_DP, k_DP) ⊆ C_MC(φ_DP, c_DP)` (`theorem_5B_cone_inclusion`) together with an
   explicit compiled attainment witness (`theorem_5B_sharp_witness`) showing `λ₂ = 1 + s²`
   saturates both cones simultaneously.
3. Strictly sharper rotation-invariant horizontal-to-vertical stress bracket (`theorem_5B_sharp_bracket`):
   `2(1 - √3 α_DP)/(1 + 2√3 α_DP) σ_zz ≤ σ_xx + σ_yy ≤ 2(1 + √3 α_DP)/(1 - 2√3 α_DP) σ_zz`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace GranularArching

/-! ## Eigenvalue Representation of `I₁` and `J₂` -/

lemma frobNormSq_eq_trace_mul {A : Mat3} (hA : A.IsHermitian) :
    frobNormSq A = (A * A).trace := by
  have hsym : ∀ i j : Fin 3, A j i = A i j := fun i j => by
    have := congr_fun (congr_fun hA.eq i) j; simpa using this
  unfold frobNormSq frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym j i]

lemma J2_eq_eig_formula {σ : Mat3} (hσ : σ.IsHermitian) :
    J2 σ = (1 / 6 : ℝ) *
      ((hσ.eigenvalues 0 - hσ.eigenvalues 1) ^ 2 +
       (hσ.eigenvalues 1 - hσ.eigenvalues 2) ^ 2 +
       (hσ.eigenvalues 0 - hσ.eigenvalues 2) ^ 2) := by
  set p := I1 σ / 3
  have hdev : (devStress σ).IsHermitian := by
    unfold devStress
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hσ.eq]
  have htr : I1 σ = hσ.eigenvalues 0 + hσ.eigenvalues 1 + hσ.eigenvalues 2 := by
    unfold I1
    have h := hσ.trace_eq_sum_eigenvalues
    simpa [Fin.sum_univ_three] using h
  have htr2 : (σ * σ).trace =
      hσ.eigenvalues 0 ^ 2 + hσ.eigenvalues 1 ^ 2 + hσ.eigenvalues 2 ^ 2 := by
    set U : Mat3 := (hσ.eigenvectorUnitary : Mat3)
    have hspec := real_spectral_eq hσ
    calc (σ * σ).trace
        = (U * Matrix.diagonal hσ.eigenvalues * Uᵀ * (U * Matrix.diagonal hσ.eigenvalues * Uᵀ)).trace := by
          rw [← hspec]
      _ = (U * (Matrix.diagonal hσ.eigenvalues * (Uᵀ * U) * Matrix.diagonal hσ.eigenvalues * Uᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal hσ.eigenvalues * Matrix.diagonal hσ.eigenvalues * Uᵀ)).trace := by
          rw [real_unitary_transpose_mul_self, Matrix.mul_one]
      _ = (Matrix.diagonal hσ.eigenvalues * Matrix.diagonal hσ.eigenvalues * (Uᵀ * U)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hσ.eigenvalues * Matrix.diagonal hσ.eigenvalues).trace := by
          rw [real_unitary_transpose_mul_self, Matrix.mul_one]
      _ = hσ.eigenvalues 0 ^ 2 + hσ.eigenvalues 1 ^ 2 + hσ.eigenvalues 2 ^ 2 := by
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, sq]
  have hfrob : frobNormSq (devStress σ) = (σ * σ).trace - I1 σ ^ 2 / 3 := by
    rw [frobNormSq_eq_trace_mul hdev]
    unfold devStress
    have hexp : (σ - (I1 σ / 3) • (1 : Mat3)) * (σ - (I1 σ / 3) • (1 : Mat3)) =
        σ * σ - (2 * (I1 σ / 3)) • σ + ((I1 σ / 3) ^ 2) • (1 : Mat3) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, I1]
    ring
  unfold J2
  rw [hfrob, htr2, htr]
  ring

lemma I1_add_smul_one (σ : Mat3) (a : ℝ) : I1 (σ + a • (1 : Mat3)) = I1 σ + 3 * a := by
  unfold I1
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  simp [smul_eq_mul]; ring

lemma J2_add_smul_one (σ : Mat3) (a : ℝ) : J2 (σ + a • (1 : Mat3)) = J2 σ := by
  unfold J2 devStress
  rw [I1_add_smul_one]
  have h : σ + a • (1 : Mat3) - ((I1 σ + 3 * a) / 3) • (1 : Mat3) =
      σ - (I1 σ / 3) • (1 : Mat3) := by
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  rw [h]

/-! ## Parameter Maps `sin φ_DP`, `φ_DP`, `c_DP` -/

lemma sinPhiDP_mem_Ioo {αDP : ℝ} (hα0 : 0 < αDP) (hα : αDP < 1 / (2 * Real.sqrt 3)) :
    0 < sinPhiDP αDP ∧ sinPhiDP αDP < 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : 12 * αDP ^ 2 < 1 := by
    have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
    have h2 : (αDP * (2 * Real.sqrt 3)) ^ 2 < 1 ^ 2 := by
      nlinarith [mul_pos hα0 (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity)]
    nlinarith [hsq3]
  have hden_pos : 0 < Real.sqrt (1 - 3 * αDP ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  unfold sinPhiDP
  refine ⟨div_pos (by linarith) hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  have hsq : (3 * αDP) ^ 2 < Real.sqrt (1 - 3 * αDP ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    nlinarith
  nlinarith

lemma phiDP_mem_Ioo {αDP : ℝ} (hα0 : 0 < αDP) (hα : αDP < 1 / (2 * Real.sqrt 3)) :
    0 < phiDP αDP ∧ phiDP αDP < Real.pi / 2 := by
  have hs := sinPhiDP_mem_Ioo hα0 hα
  unfold phiDP
  refine ⟨Real.arcsin_pos.mpr hs.1, ?_⟩
  exact Real.arcsin_lt_pi_div_two.mpr hs.2

lemma sin_phiDP {αDP : ℝ} (hα0 : 0 < αDP) (hα : αDP < 1 / (2 * Real.sqrt 3)) :
    Real.sin (phiDP αDP) = sinPhiDP αDP := by
  have hs := sinPhiDP_mem_Ioo hα0 hα
  unfold phiDP
  exact Real.sin_arcsin (by linarith) hs.2.le

lemma cos_phiDP {αDP : ℝ} (hα0 : 0 < αDP) (hα : αDP < 1 / (2 * Real.sqrt 3)) :
    Real.cos (phiDP αDP) = Real.sqrt (1 - 12 * αDP ^ 2) / Real.sqrt (1 - 3 * αDP ^ 2) := by
  have hφ := phiDP_mem_Ioo hα0 hα
  have hc_pos := cos_pos_of_mem_Ioo hφ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : 12 * αDP ^ 2 < 1 := by
    have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
    nlinarith [mul_pos hα0 (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity), hsq3]
  have hden_pos : 0 < Real.sqrt (1 - 3 * αDP ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hrhs_pos : 0 < Real.sqrt (1 - 12 * αDP ^ 2) / Real.sqrt (1 - 3 * αDP ^ 2) :=
    div_pos (Real.sqrt_pos.mpr (by linarith)) hden_pos
  have hsq : Real.cos (phiDP αDP) ^ 2 =
      (Real.sqrt (1 - 12 * αDP ^ 2) / Real.sqrt (1 - 3 * αDP ^ 2)) ^ 2 := by
    have h1 : Real.cos (phiDP αDP) ^ 2 = 1 - Real.sin (phiDP αDP) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (phiDP αDP)]
    rw [h1, sin_phiDP hα0 hα, sinPhiDP, div_pow, div_pow,
      Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by linarith)]
    field_simp [show (1 : ℝ) - 3 * αDP ^ 2 ≠ 0 by nlinarith]
    ring
  nlinarith

lemma cDP_div_tan_phiDP {αDP kDP : ℝ} (hα0 : 0 < αDP) (hα : αDP < 1 / (2 * Real.sqrt 3)) :
    cDP αDP kDP / Real.tan (phiDP αDP) = kDP / (3 * αDP) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : 12 * αDP ^ 2 < 1 := by
    have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
    nlinarith [mul_pos hα0 (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity), hsq3]
  have h1 : 0 < Real.sqrt (1 - 12 * αDP ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < Real.sqrt (1 - 3 * αDP ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [Real.tan_eq_sin_div_cos, sin_phiDP hα0 hα, cos_phiDP hα0 hα, sinPhiDP, cDP]
  rw [div_div_div_cancel_right₀ h2.ne']
  field_simp [h1.ne', hα0.ne']

/-! ## Eigenvalue Bounds and Sharp Cone Inclusion (Theorem 5B) -/

/-- Exact eigenvalue bounds for cohesionless Drucker--Prager tensors (`k_DP = 0`). -/
theorem dp_zero_eig_bounds {αDP : ℝ} (hα0 : 0 < αDP) (_hα : αDP < 1 / (2 * Real.sqrt 3))
    {σ : Mat3} (hσ : InDruckerPrager αDP 0 σ) (i : Fin 3) :
    ((1 - 2 * Real.sqrt 3 * αDP) / 3) * I1 σ ≤ hσ.1.eigenvalues i ∧
    hσ.1.eigenvalues i ≤ ((1 + 2 * Real.sqrt 3 * αDP) / 3) * I1 σ := by
  rcases hσ with ⟨hh, hJ2, hI1⟩
  simp only [add_zero, zero_div] at hJ2 hI1
  have hJ2_eq := J2_eq_eig_formula hh
  have hI1_eq : I1 σ = hh.eigenvalues 0 + hh.eigenvalues 1 + hh.eigenvalues 2 := by
    unfold I1; simpa [Fin.sum_univ_three] using hh.trace_eq_sum_eigenvalues
  have hJ2_nn : 0 ≤ J2 σ := by rw [hJ2_eq]; positivity
  have hJ2_sq : J2 σ ≤ (αDP * I1 σ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ2 2
    rwa [Real.sq_sqrt hJ2_nn] at h
  -- For ANY i ∈ Fin 3, (I1 - 3 λ_i)^2 ≤ 12 J2!
  have hquad : (I1 σ - 3 * hh.eigenvalues i) ^ 2 ≤ 12 * J2 σ := by
    rw [hJ2_eq, hI1_eq]
    set l0 := hh.eigenvalues 0
    set l1 := hh.eigenvalues 1
    set l2 := hh.eigenvalues 2
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hid : 12 * ((1 / 6 : ℝ) * ((l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l0 - l2) ^ 2)) -
          (l0 + l1 + l2 - 3 * l0) ^ 2 = 3 * (l1 - l2) ^ 2 := by ring
      nlinarith [sq_nonneg (l1 - l2)]
    · have hid : 12 * ((1 / 6 : ℝ) * ((l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l0 - l2) ^ 2)) -
          (l0 + l1 + l2 - 3 * l1) ^ 2 = 3 * (l0 - l2) ^ 2 := by ring
      nlinarith [sq_nonneg (l0 - l2)]
    · have hid : 12 * ((1 / 6 : ℝ) * ((l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l0 - l2) ^ 2)) -
          (l0 + l1 + l2 - 3 * l2) ^ 2 = 3 * (l0 - l1) ^ 2 := by ring
      nlinarith [sq_nonneg (l0 - l1)]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbd_sq : (I1 σ - 3 * hh.eigenvalues i) ^ 2 ≤ (2 * Real.sqrt 3 * αDP * I1 σ) ^ 2 := by
    calc (I1 σ - 3 * hh.eigenvalues i) ^ 2 ≤ 12 * J2 σ := hquad
      _ ≤ 12 * (αDP * I1 σ) ^ 2 := by linarith
      _ = (2 * Real.sqrt 3 * αDP * I1 σ) ^ 2 := by nlinarith [hsq3]
  have hrhs_nn : 0 ≤ 2 * Real.sqrt 3 * αDP * I1 σ := by positivity
  constructor <;> nlinarith

/-- Core algebraic inequality of Theorem 5B: for `lam1 ≥ λ₂ ≥ lam3 > 0`, the Lode minimizer
`t_* = s²` proves `(lam1 - lam3)² / (lam1 + lam3)² ≤ 9 α_DP² / (1 - 3 α_DP²)` whenever `√J₂ ≤ α_DP I₁`. -/
lemma dp_lode_ineq {αDP x y z : ℝ} (hα0 : 0 < αDP) (hα : αDP < 1 / (2 * Real.sqrt 3))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hJ2 : (1 / 6 : ℝ) * ((x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2) ≤ αDP ^ 2 * (x + y + z) ^ 2) :
    x ≤ K_p (phiDP αDP) * z := by
  by_cases hxz : x ≤ z
  · have hKp_gt := K_p_gt_one (phiDP_mem_Ioo hα0 hα)
    nlinarith
  · push Not at hxz
    set m : ℝ := (x + z) / 2
    have hm : 0 < m := by dsimp [m]; linarith
    set s : ℝ := (x - z) / (x + z)
    set t : ℝ := (y - m) / m
    have hs_pos : 0 < s := by dsimp [s]; exact div_pos (by linarith) (by linarith)
    have hs_lt1 : s < 1 := by
      dsimp [s]; rw [div_lt_one (by linarith)]; linarith
    have hx_eq : x = m * (1 + s) := by
      dsimp [m, s]; have hne : x + z ≠ 0 := by linarith
      field_simp [hne]; ring
    have hz_eq : z = m * (1 - s) := by
      dsimp [m, s]; have hne : x + z ≠ 0 := by linarith
      field_simp [hne]; ring
    have hy_eq : y = m * (1 + t) := by dsimp [t]; field_simp [hm.ne']; ring
    have hI1_eq : x + y + z = m * (3 + t) := by rw [hx_eq, hy_eq, hz_eq]; ring
    have hJ2_eq : (1 / 6 : ℝ) * ((x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2) =
        m ^ 2 * (s ^ 2 + t ^ 2 / 3) := by
      rw [hx_eq, hy_eq, hz_eq]; ring
    have hdiv_m : s ^ 2 + t ^ 2 / 3 ≤ αDP ^ 2 * (3 + t) ^ 2 := by
      rw [hJ2_eq, hI1_eq] at hJ2
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      nlinarith
    -- Key algebraic identity (Lode minimizer t_* = s²):
    -- 3(3 + s²)(s² + t²/3) - s²(3 + t)² = (3 + t) ... wait:
    -- 3(3 + s²)(s² + t²/3) - s²(3 + t)² = (t - s²)² * ... LET'S CHECK!
    -- 3(3+s²)(s² + t²/3) = (3+s²)(3s² + t²) = 9s² + 3t² + 3s⁴ + s²t²
    -- s²(3+t)² = 9s² + 6s²t + s²t²
    -- DIFFERENCE = 3t² - 6s²t + 3s⁴ = 3 (t - s²)² ≥ 0!! EXACT IDENTITY!!
    have hlode : s ^ 2 * (3 + t) ^ 2 ≤ 3 * (3 + s ^ 2) * (s ^ 2 + t ^ 2 / 3) := by
      have hid : 3 * (3 + s ^ 2) * (s ^ 2 + t ^ 2 / 3) - s ^ 2 * (3 + t) ^ 2 = 3 * (t - s ^ 2) ^ 2 := by
        ring
      nlinarith [sq_nonneg (t - s ^ 2)]
    have h3t_pos : 0 < 3 + t := by
      have : 0 < x + y + z := by linarith
      rw [hI1_eq] at this; nlinarith
    have hs_bound : s ^ 2 ≤ 3 * (3 + s ^ 2) * αDP ^ 2 := by
      have h1 : s ^ 2 * (3 + t) ^ 2 ≤ 3 * (3 + s ^ 2) * (αDP ^ 2 * (3 + t) ^ 2) :=
        le_trans hlode (mul_le_mul_of_nonneg_left hdiv_m (by positivity))
      have h3t2 : 0 < (3 + t) ^ 2 := sq_pos_of_pos h3t_pos
      nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h12 : 12 * αDP ^ 2 < 1 := by
      have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
      nlinarith [mul_pos hα0 (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity), hsq3]
    have hsin_sq : s ^ 2 ≤ sinPhiDP αDP ^ 2 := by
      have hden : 0 < 1 - 3 * αDP ^ 2 := by nlinarith
      have hrhs : sinPhiDP αDP ^ 2 = 9 * αDP ^ 2 / (1 - 3 * αDP ^ 2) := by
        unfold sinPhiDP; rw [div_pow, Real.sq_sqrt hden.le]; ring
      rw [hrhs, le_div_iff₀ hden]
      nlinarith
    have hsin_le : s ≤ Real.sin (phiDP αDP) := by
      rw [sin_phiDP hα0 hα]
      have hsp := (sinPhiDP_mem_Ioo hα0 hα).1
      nlinarith
    have hs_lt_one := (sinPhiDP_mem_Ioo hα0 hα).2
    have hsin_lt1 : Real.sin (phiDP αDP) < 1 := by rwa [sin_phiDP hα0 hα]
    unfold K_p
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h1 : x - z ≤ Real.sin (phiDP αDP) * (x + z) := by
      dsimp [s] at hsin_le
      rwa [div_le_iff₀ (by linarith)] at hsin_le
    linarith

/-- **Theorem 5B(1) (Exact Sharp Drucker--Prager to Mohr--Coulomb Cone Inclusion).**
For every `0 < α_DP < 1/(2√3)` and `k_DP ≥ 0`,
`C_DP(α_DP, k_DP) ⊆ C_MC(φ_DP, c_DP)` with `sin φ_DP = 3 α_DP / √(1 - 3 α_DP²)` and
`c_DP = k_DP / √(1 - 12 α_DP²)`. -/
theorem theorem_5B_cone_inclusion {αDP kDP : ℝ} (hα0 : 0 < αDP)
    (hα : αDP < 1 / (2 * Real.sqrt 3)) (_hk : 0 ≤ kDP)
    {σ : Mat3} (hσ : InDruckerPrager αDP kDP σ) :
    InMohrCoulomb (phiDP αDP) (cDP αDP kDP) σ := by
  unfold InMohrCoulomb
  rw [cDP_div_tan_phiDP hα0 hα]
  set σtilde : Mat3 := σ + (kDP / (3 * αDP)) • (1 : Mat3)
  have htilde_dp : InDruckerPrager αDP 0 σtilde := by
    rcases hσ with ⟨hh, hJ2, hI1⟩
    refine ⟨isHermitian_add_smul_one hh _, ?_, ?_⟩
    · rw [J2_add_smul_one, I1_add_smul_one, add_zero]
      have h1 : αDP * (I1 σ + 3 * (kDP / (3 * αDP))) = αDP * I1 σ + kDP := by
        field_simp [hα0.ne']
      linarith
    · rw [I1_add_smul_one, zero_div, add_zero]
      have h1 : I1 σ + 3 * (kDP / (3 * αDP)) = I1 σ + kDP / αDP := by
        field_simp [hα0.ne']
      linarith
  have hh := htilde_dp.1
  have hI1_nn : 0 ≤ I1 σtilde := by
    have := htilde_dp.2.2; simpa using this
  have hJ2_le : Real.sqrt (J2 σtilde) ≤ αDP * I1 σtilde := by
    have := htilde_dp.2.1; simpa using this
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : 2 * Real.sqrt 3 * αDP < 1 := by
    have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
    linarith
  by_cases hI1_zero : I1 σtilde = 0
  · have hJ2_zero : J2 σtilde = 0 := by
      have h1 : Real.sqrt (J2 σtilde) ≤ 0 := by rwa [hI1_zero, mul_zero] at hJ2_le
      have h2 : Real.sqrt (J2 σtilde) = 0 := le_antisymm h1 (Real.sqrt_nonneg _)
      have hJ2_nn : 0 ≤ J2 σtilde := by rw [J2_eq_eig_formula hh]; positivity
      have := Real.sq_sqrt hJ2_nn; rw [h2] at this; linarith
    have hall0 : ∀ i : Fin 3, hh.eigenvalues i = 0 := by
      have htr : hh.eigenvalues 0 + hh.eigenvalues 1 + hh.eigenvalues 2 = 0 := by
        have := hh.trace_eq_sum_eigenvalues
        have hI1' : I1 σtilde = ∑ i : Fin 3, hh.eigenvalues i := by
          unfold I1; simpa using this
        rw [Fin.sum_univ_three] at hI1'; linarith
      rw [J2_eq_eig_formula hh] at hJ2_zero
      have h01 : hh.eigenvalues 0 = hh.eigenvalues 1 := by
        nlinarith [sq_nonneg (hh.eigenvalues 0 - hh.eigenvalues 1),
          sq_nonneg (hh.eigenvalues 1 - hh.eigenvalues 2),
          sq_nonneg (hh.eigenvalues 0 - hh.eigenvalues 2)]
      have h12' : hh.eigenvalues 1 = hh.eigenvalues 2 := by
        nlinarith [sq_nonneg (hh.eigenvalues 0 - hh.eigenvalues 1),
          sq_nonneg (hh.eigenvalues 1 - hh.eigenvalues 2),
          sq_nonneg (hh.eigenvalues 0 - hh.eigenvalues 2)]
      intro i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    exact ⟨hh, fun i => by rw [hall0 i], fun i j => by rw [hall0 i, hall0 j, mul_zero]⟩
  · have hI1_pos : 0 < I1 σtilde := lt_of_le_of_ne hI1_nn (Ne.symm hI1_zero)
    have heig_pos : ∀ i : Fin 3, 0 < hh.eigenvalues i := fun i => by
      have hlow := (dp_zero_eig_bounds hα0 hα htilde_dp i).1
      have hcoef : 0 < (1 - 2 * Real.sqrt 3 * αDP) / 3 := by linarith
      exact lt_of_lt_of_le (mul_pos hcoef hI1_pos) hlow
    have hJ2_sq : (1 / 6 : ℝ) *
        ((hh.eigenvalues 0 - hh.eigenvalues 1) ^ 2 +
         (hh.eigenvalues 1 - hh.eigenvalues 2) ^ 2 +
         (hh.eigenvalues 0 - hh.eigenvalues 2) ^ 2) ≤
        αDP ^ 2 * (hh.eigenvalues 0 + hh.eigenvalues 1 + hh.eigenvalues 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ2_le 2
      have hJ2_nn : 0 ≤ J2 σtilde := by rw [J2_eq_eig_formula hh]; positivity
      rw [Real.sq_sqrt hJ2_nn, mul_pow, J2_eq_eig_formula hh] at h1
      have hI1_eq : I1 σtilde = hh.eigenvalues 0 + hh.eigenvalues 1 + hh.eigenvalues 2 := by
        unfold I1; simpa [Fin.sum_univ_three] using hh.trace_eq_sum_eigenvalues
      rwa [hI1_eq] at h1
    refine ⟨hh, fun i => (heig_pos i).le, fun i j => ?_⟩
    have hKp1 := K_p_gt_one (phiDP_mem_Ioo hα0 hα)
    have hdiag_le : ∀ k : Fin 3, hh.eigenvalues k ≤ K_p (phiDP αDP) * hh.eigenvalues k := fun k => by
      calc hh.eigenvalues k = 1 * hh.eigenvalues k := (one_mul _).symm
        _ ≤ K_p (phiDP αDP) * hh.eigenvalues k :=
          mul_le_mul_of_nonneg_right hKp1.le (heig_pos k).le
    have hperm : ∀ a b c : ℝ,
        (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 =
          (hh.eigenvalues 0 - hh.eigenvalues 1) ^ 2 +
          (hh.eigenvalues 1 - hh.eigenvalues 2) ^ 2 +
          (hh.eigenvalues 0 - hh.eigenvalues 2) ^ 2 →
        a + b + c = hh.eigenvalues 0 + hh.eigenvalues 1 + hh.eigenvalues 2 →
        0 < a → 0 < b → 0 < c → a ≤ K_p (phiDP αDP) * c := by
      intro a b c h1 h2 ha hb hc
      exact dp_lode_ineq hα0 hα ha hb hc (by rw [h1, h2]; exact hJ2_sq)
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hdiag_le 0
    · exact hperm _ _ _ (by ring) (by ring) (heig_pos 0) (heig_pos 2) (heig_pos 1)
    · exact hperm _ _ _ (by ring) (by ring) (heig_pos 0) (heig_pos 1) (heig_pos 2)
    · exact hperm _ _ _ (by ring) (by ring) (heig_pos 1) (heig_pos 2) (heig_pos 0)
    · exact hdiag_le 1
    · exact hperm _ _ _ (by ring) (by ring) (heig_pos 1) (heig_pos 0) (heig_pos 2)
    · exact hperm _ _ _ (by ring) (by ring) (heig_pos 2) (heig_pos 1) (heig_pos 0)
    · exact hperm _ _ _ (by ring) (by ring) (heig_pos 2) (heig_pos 0) (heig_pos 1)
    · exact hdiag_le 2

/-- **Theorem 5B(1) Sharpness Witness**: at `s = sin φ_DP`, the diagonal tensor
`diag(1 + s, 1 + s², 1 - s)` lies in `C_DP(α_DP, 0)` and attains both cone boundaries
simultaneously (`√J₂ = α_DP I₁` and `(1 + s) = K_p(φ_DP) (1 - s)`). -/
theorem theorem_5B_sharp_witness {αDP : ℝ} (hα0 : 0 < αDP)
    (hα : αDP < 1 / (2 * Real.sqrt 3)) :
    let s := sinPhiDP αDP
    let σ : Mat3 := Matrix.diagonal ![1 + s, 1 + s ^ 2, 1 - s]
    InDruckerPrager αDP 0 σ ∧
    Real.sqrt (J2 σ) = αDP * I1 σ ∧
    1 + s = K_p (phiDP αDP) * (1 - s) := by
  intro s σ
  have hs := sinPhiDP_mem_Ioo hα0 hα
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : 12 * αDP ^ 2 < 1 := by
    have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
    nlinarith [mul_pos hα0 (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity), hsq3]
  have hs_sq : s ^ 2 = 9 * αDP ^ 2 / (1 - 3 * αDP ^ 2) := by
    dsimp [s, sinPhiDP]; rw [div_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hσ_herm : σ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [σ]
  have hI1_val : I1 σ = 3 + s ^ 2 := by
    simp [I1, σ, Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring
  have hJ2_val : J2 σ = s ^ 2 * (3 + s ^ 2) / 3 := by
    unfold J2 devStress frobNormSq frobInner
    rw [hI1_val]
    simp [σ, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
    ring
  have hJ2_eq_sq : J2 σ = (αDP * I1 σ) ^ 2 := by
    rw [hJ2_val, hI1_val]
    have hrel : s ^ 2 * (1 - 3 * αDP ^ 2) = 9 * αDP ^ 2 := by
      rw [hs_sq]; exact div_mul_cancel₀ _ (by nlinarith)
    have h3s : 3 * (3 + s ^ 2) * αDP ^ 2 = s ^ 2 := by linarith
    nlinarith [h3s]
  have hsqrt_eq : Real.sqrt (J2 σ) = αDP * I1 σ := by
    rw [hJ2_eq_sq, Real.sqrt_sq (by rw [hI1_val]; positivity)]
  refine ⟨⟨hσ_herm, by simp [hsqrt_eq], by rw [hI1_val]; simp; positivity⟩, hsqrt_eq, ?_⟩
  unfold K_p
  rw [sin_phiDP hα0 hα]
  change 1 + s = (1 + s) / (1 - s) * (1 - s)
  field_simp [show (1 : ℝ) - s ≠ 0 by linarith [hs.2]]

/-- **Theorem 5B(2) (Strictly Sharper Cohesionless Drucker--Prager Horizontal-to-Vertical Bracket).**
For every `σ ∈ C_DP(α_DP, 0)` with `0 < α_DP < 1/(2√3)` and every orthonormal frame `(e₁, e₂, e₃)`,
`2(1 - √3 α_DP)/(1 + 2√3 α_DP) σ_zz ≤ σ_xx + σ_yy ≤ 2(1 + √3 α_DP)/(1 - 2√3 α_DP) σ_zz`. -/
theorem theorem_5B_sharp_bracket {αDP : ℝ} (hα0 : 0 < αDP)
    (hα : αDP < 1 / (2 * Real.sqrt 3))
    {σ : Mat3} (hσ : InDruckerPrager αDP 0 σ)
    {e₁ e₂ e₃ : Vec3} (hframe : IsOrthonormalFrame3 e₁ e₂ e₃) :
    (2 * (1 - Real.sqrt 3 * αDP) / (1 + 2 * Real.sqrt 3 * αDP)) * normalStress σ e₃ ≤
      normalStress σ e₁ + normalStress σ e₂ ∧
    normalStress σ e₁ + normalStress σ e₂ ≤
      (2 * (1 + Real.sqrt 3 * αDP) / (1 - 2 * Real.sqrt 3 * αDP)) * normalStress σ e₃ := by
  have h12 : 2 * Real.sqrt 3 * αDP < 1 := by
    have h1 : αDP * (2 * Real.sqrt 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα
    linarith
  have hh := hσ.1
  have hI1_nn : 0 ≤ I1 σ := by have := hσ.2.2; simpa using this
  -- Trace invariance in any orthonormal frame: σ_xx + σ_yy + σ_zz = I1(σ)
  set Q : Mat3 := Matrix.of fun i j => match j with | 0 => e₁ i | 1 => e₂ i | 2 => e₃ i
  have hQtQ : Qᵀ * Q = 1 := by
    have h00 : e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = 1 := by
      simpa [vec3NormSq, dotProduct, Fin.sum_univ_three] using hframe.1
    have h11 : e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 + e₂ 2 * e₂ 2 = 1 := by
      simpa [vec3NormSq, dotProduct, Fin.sum_univ_three] using hframe.2.1
    have h22 : e₃ 0 * e₃ 0 + e₃ 1 * e₃ 1 + e₃ 2 * e₃ 2 = 1 := by
      simpa [vec3NormSq, dotProduct, Fin.sum_univ_three] using hframe.2.2.1
    have h01 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hframe.2.2.2.1
    have h02 : e₁ 0 * e₃ 0 + e₁ 1 * e₃ 1 + e₁ 2 * e₃ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hframe.2.2.2.2.1
    have h12 : e₂ 0 * e₃ 0 + e₂ 1 * e₃ 1 + e₂ 2 * e₃ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hframe.2.2.2.2.2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have htrace_frame : normalStress σ e₁ + normalStress σ e₂ + normalStress σ e₃ = I1 σ := by
    have htr : (Qᵀ * σ * Q).trace = σ.trace := by
      calc (Qᵀ * σ * Q).trace = (Q * (Qᵀ * σ)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Q * Qᵀ) * σ).trace := by rw [Matrix.mul_assoc]
        _ = σ.trace := by rw [hQQt, Matrix.one_mul]
    rw [I1, ← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Q, Matrix.of_apply, normalStress, dotProduct, Matrix.mulVec]
    ring
  have hlow : ((1 - 2 * Real.sqrt 3 * αDP) / 3) * I1 σ ≤ normalStress σ e₃ :=
    normalStress_ge_min_eig hh hframe.2.2.1 (fun i => (dp_zero_eig_bounds hα0 hα hσ i).1)
  have hhigh : normalStress σ e₃ ≤ ((1 + 2 * Real.sqrt 3 * αDP) / 3) * I1 σ :=
    normalStress_le_max_eig hh hframe.2.2.1 (fun i => (dp_zero_eig_bounds hα0 hα hσ i).2)
  have hsum_eq : normalStress σ e₁ + normalStress σ e₂ = I1 σ - normalStress σ e₃ := by linarith
  rw [hsum_eq]
  have hd1 : 0 < 1 + 2 * Real.sqrt 3 * αDP := by positivity
  have hd2 : 0 < 1 - 2 * Real.sqrt 3 * αDP := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd2]
    nlinarith

end GranularArching
