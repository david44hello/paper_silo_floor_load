-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.DruckerPrager
public import GranularArching.Theorems.SiloFloor
public import GranularArching.Theorems.SiloUpper
public import GranularArching.Theorems.Hopper
public import GranularArching.Theorems.Sandpile
public import GranularArching.Theorems.Unification
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Non-Vacuous Compiled Witnesses for S078

Demonstrates that all definitions and external textbook inputs in `GranularArching.Defs`
are simultaneously satisfied by concrete, non-degenerate, nonzero physical stress fields
(not merely zero or trivial cases):
1. Nonzero isotropic stress `p • I` (`p > 0`) lies strictly in `C_MC(φ, 0)` for every
   `φ ∈ (0, π/2)`.
2. Concrete non-isotropic Mohr--Coulomb tensor `diag(3, 2, 1)` saturates `C_MC(π/6, 0)`
   with `σ ≠ 0` and `J₂(σ) = 1 > 0`.
3. Concrete non-isotropic Drucker--Prager witness `diag(1 + s, 1 + s², 1 - s)` at
   `α_DP = 1/6` belongs to `C_DP(1/6, 0)` and `C_MC(φ_DP(1/6), 0)` with `σ ≠ 0`.
4. Non-vacuous regime witness showing `μ_w^{crit}(π/6) < 1/2`, `0 < K_-(π/6, 1/2)`, and
   `1 < K_+(π/6, 1/2)`.
5. Concrete compiled proof of `SatisfiesGaussGreen` (textbook `[OT-1]`) for nonzero constant
   isotropic stress `σ(x) = p • I` (`p > 0`, `div σ = 0`) on the 3D unit square silo
   `Ω = (0, 1)³ = siloDomain unitSquare 1` proved directly from Mathlib's Fubini theorem
   (`MeasureTheory.volume_preserving_piFinSuccAbove`) and Fundamental Theorem of Calculus
   (`intervalIntegral.integral_eq_sub_of_hasDerivAt`), simultaneously satisfying
   `InMohrCoulombZero φ (p • I)` and `bottomForce unitSquare 1 t_n = p > 0`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching

/-- Concrete nonzero isotropic stress `p • I` (`p > 0`) lies in `C_MC(φ, 0)` for every `φ ∈ (0, π/2)`. -/
theorem witness_isotropic_mem_mc {φ p : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hp : 0 < p) :
    InMohrCoulombZero φ (p • (1 : Mat3)) ∧ (p • (1 : Mat3)) ≠ 0 := by
  have hh : (p • (1 : Mat3)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  have hmem : InMohrCoulombZero φ (p • (1 : Mat3)) := by
    rw [lemma_1_mc_equiv_zero hφ hh]
    intro n hn
    have hns : normalStress (p • (1 : Mat3)) n = p := by
      unfold normalStress
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hn' : dotProduct n n = 1 := hn
      rw [hn', mul_one]
    have hsh : shearTraction (p • (1 : Mat3)) n = 0 := by
      unfold shearTraction
      rw [hns, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    rw [hns, hsh]
    refine ⟨hp.le, ?_⟩
    have h0 : vec3Norm (0 : Vec3) = 0 := by simp [vec3Norm, vec3NormSq, dotProduct]
    rw [h0]
    exact mul_nonneg hp.le (tan_pos_of_mem_Ioo hφ).le
  refine ⟨hmem, ?_⟩
  intro h0
  have := congr_fun (congr_fun h0 0) 0
  simp at this
  linarith

/-- Concrete non-isotropic nonzero tensor `diag(3, 2, 1)` belongs to `C_MC(π/6, 0)`
(`φ = 30°`, `K_p = 3`), has nonzero deviatoric stress `J₂ = 1 > 0`, and saturates
`λ_max = K_p λ_min`. -/
theorem witness_anisotropic_mc_thirty_deg :
    let σ : Mat3 := Matrix.diagonal ![3, 2, 1]
    InMohrCoulombZero (Real.pi / 6) σ ∧ J2 σ = 1 ∧ σ ≠ 0 := by
  intro σ
  have hφ : 0 < Real.pi / 6 ∧ Real.pi / 6 < Real.pi / 2 := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hKp : K_p (Real.pi / 6) = 3 := by unfold K_p; rw [Real.sin_pi_div_six]; norm_num
  have hmem : InMohrCoulombZero (Real.pi / 6) σ := by
    set U1 : Matrix.unitaryGroup (Fin 3) ℝ := 1
    have h := conj_diagonal_mem_mc hφ U1 ![3, 2, 1]
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by
        fin_cases i
        · simp [hKp]
        · simp [hKp]; norm_num
        · simp [hKp])
    simpa [U1, σ] using h
  have hJ2 : J2 σ = 1 := by
    unfold J2 devStress frobNormSq frobInner I1
    simp [σ, Matrix.trace, Matrix.diag, Matrix.diagonal, Fin.sum_univ_three]
    norm_num
  refine ⟨hmem, hJ2, ?_⟩
  intro h0
  have := congr_fun (congr_fun h0 0) 0
  simp [σ] at this

/-- Concrete nonzero Drucker--Prager witness: `σ = diag(1 + s, 1 + s², 1 - s)` at `α_DP = 1/6`
belongs to `C_DP(1/6, 0)` and `C_MC(φ_DP(1/6), 0)` with `σ ≠ 0` and `J₂(σ) > 0`. -/
theorem witness_drucker_prager_nondegenerate :
    let α : ℝ := 1 / 6
    let s := sinPhiDP α
    let σ : Mat3 := Matrix.diagonal ![1 + s, 1 + s ^ 2, 1 - s]
    InDruckerPrager α 0 σ ∧ InMohrCoulomb (phiDP α) 0 σ ∧ σ ≠ 0 := by
  intro α s σ
  have hα0 : 0 < α := by norm_num [α]
  have hα : α < 1 / (2 * Real.sqrt 3) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    have h1 : (2 * Real.sqrt 3 * α) ^ 2 < 1 ^ 2 := by dsimp [α]; nlinarith [hsq3]
    nlinarith [mul_pos (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity) hα0]
  have hw := theorem_5B_sharp_witness hα0 hα
  have hmc := theorem_5B_cone_inclusion hα0 hα le_rfl hw.1
  have hc0 : cDP α 0 = 0 := by simp [cDP]
  rw [hc0] at hmc
  refine ⟨hw.1, hmc, ?_⟩
  intro h0
  have h1 := congr_fun (congr_fun h0 0) 0
  simp [σ] at h1
  have hs := (sinPhiDP_mem_Ioo hα0 hα).1
  linarith

/-- Non-vacuity witness for Corollary 1.1 and Theorem 4(3): at `φ = 30°`, `μ_w = 1/2 > μ_w^{crit}(30°)`
is strictly in the passive-Janssen-forbidden regime, and the Drucker--Prager bracket strictly
tightens Mohr--Coulomb `2 K_a` and `2 K_p`. -/
theorem witness_nonvacuous_regimes :
    muCrit (Real.pi / 6) < (1 / 2 : ℝ) ∧
    (0 : ℝ) < K_minus (Real.pi / 6) (1 / 2) ∧
    1 < K_plus (Real.pi / 6) (1 / 2) := by
  have hφ : 0 < Real.pi / 6 ∧ Real.pi / 6 < Real.pi / 2 := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcrit : muCrit (Real.pi / 6) = Real.sqrt 3 / 6 :=
    (corollary_1_1_thirty_degrees (R := 1) (ρ := 1) (g := 1)).1
  have hlt1 : muCrit (Real.pi / 6) < 1 / 2 := by
    rw [hcrit]
    have h1 : (Real.sqrt 3 / 6) ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [div_pow, hsq3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hη : (1 / 2 : ℝ) < 1 / Real.tan (Real.pi / 6) := by
    have htan : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hs3]
    rw [htan, one_div_one_div]
    nlinarith [hsq3, Real.sqrt_nonneg 3]
  refine ⟨hlt1, K_minus_pos hφ, ?_⟩
  have hgt := K_plus_gt_threshold hφ (by norm_num) hη
  linarith [sin_pos_of_mem_Ioo hφ]

/-! ## Concrete 3D Unit-Cube `SatisfiesGaussGreen` Witness (`[OT-1]`) -/

/-- Open unit square `(0, 1)² ⊂ ℝ²`. -/
def unitSquare : Set Vec2 := Set.univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1

/-- Open unit cube `(0, 1)³ ⊂ ℝ³`. -/
def unitCube : Set Vec3 := Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1

/-- Outward unit normal on the 6 open faces of `(0, 1)³`. -/
def cubeOutwardNormal (x : Vec3) : Vec3 :=
  if x 0 = 1 then eX else if x 0 = 0 then -eX
  else if x 1 = 1 then eY else if x 1 = 0 then -eY
  else if x 2 = 1 then eZ else if x 2 = 0 then -eZ
  else 0

/-- Surface measure on the face `{x_k = s}` of `(0, 1)³`. -/
def cubeFaceMeasure (k : Fin 3) (s : ℝ) : Measure Vec3 :=
  (volume.restrict unitSquare).map (fun y => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y)

/-- Total boundary surface measure on `∂((0, 1)³)` (sum of the 6 unit square faces). -/
def unitCubeBoundaryMeasure : Measure Vec3 :=
  cubeFaceMeasure 0 1 + cubeFaceMeasure 0 0 +
  cubeFaceMeasure 1 1 + cubeFaceMeasure 1 0 +
  cubeFaceMeasure 2 1 + cubeFaceMeasure 2 0

private lemma insertNth_zero_eq (s : ℝ) (y : Vec2) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) s y = ![s, y 0, y 1] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth_one_eq (s : ℝ) (y : Vec2) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) s y = ![y 0, s, y 1] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth_two_eq (s : ℝ) (y : Vec2) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) s y = ![y 0, y 1, s] := by
  ext i; fin_cases i <;> rfl

private lemma unitCube_eq_siloDomain : unitCube = siloDomain unitSquare 1 := by
  ext x
  simp only [unitCube, siloDomain, unitSquare, Set.mem_pi, Set.mem_univ, true_imp_iff,
    Set.mem_ofPred_eq, horiz]
  constructor
  · intro hx
    refine ⟨fun i => ?_, (hx 2).1, (hx 2).2⟩
    fin_cases i
    · simpa using hx 0
    · simpa using hx 1
  · rintro ⟨hxy, hz0, hz1⟩ i
    fin_cases i
    · simpa using hxy 0
    · simpa using hxy 1
    · exact ⟨hz0, hz1⟩

private lemma closure_unitCube :
    closure unitCube = Set.univ.pi fun _ : Fin 3 => Icc (0 : ℝ) 1 := by
  rw [unitCube, closure_pi_set]
  ext x
  simp [closure_Ioo (zero_ne_one' ℝ)]

private lemma insertNth_mem_closure_unitCube (k : Fin 3) {y : Vec2} (hy : y ∈ unitSquare)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y ∈ closure unitCube := by
  rw [closure_unitCube]
  have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hy 0 (Set.mem_univ 0))
  have hy1 : y 1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hy 1 (Set.mem_univ 1))
  intro i _
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) t y i ∈ Icc 0 1
    rw [insertNth_zero_eq]; fin_cases i <;> assumption
  | 1, _ =>
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) t y i ∈ Icc 0 1
    rw [insertNth_one_eq]; fin_cases i <;> assumption
  | 2, _ =>
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) t y i ∈ Icc 0 1
    rw [insertNth_two_eq]; fin_cases i <;> assumption

private lemma hasDerivAt_coord_insertNth {U : Set Vec3} {v : Vec3 → Vec3}
    (hU : IsOpen U) (hsub : closure unitCube ⊆ U) (hv : ContDiffOn ℝ 1 v U)
    (k : Fin 3) {y : Vec2} (hy : y ∈ unitSquare) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) k)
      (gradVec v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y) k k) t := by
  have hxU : Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y ∈ U :=
    hsub (insertNth_mem_closure_unitCube k hy ht)
  have hv_comp : ContDiffOn ℝ 1 (fun z : Vec3 => v z k) U :=
    (contDiff_coord k).comp_contDiffOn hv
  have hfderiv : HasFDerivAt (fun z : Vec3 => v z k)
      (fderiv ℝ (fun z : Vec3 => v z k) (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y))
      (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y) :=
    (hv_comp.differentiableOn (by norm_num) _ hxU).differentiableAt (hU.mem_nhds hxU)
      |>.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y)
      (Pi.single k 1) t := by
    have h1 : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y i)
        ((Pi.single k (1 : ℝ) : Vec3) i) t := by
      intro i
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) s y i)
          ((Pi.single (0 : Fin 3) (1 : ℝ) : Vec3) i) t
        simp_rw [insertNth_zero_eq]; fin_cases i
        · simpa using hasDerivAt_id' t
        · simpa using hasDerivAt_const t (y 0)
        · simpa using hasDerivAt_const t (y 1)
      | 1, _ =>
        change HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) s y i)
          ((Pi.single (1 : Fin 3) (1 : ℝ) : Vec3) i) t
        simp_rw [insertNth_one_eq]; fin_cases i
        · simpa using hasDerivAt_const t (y 0)
        · simpa using hasDerivAt_id' t
        · simpa using hasDerivAt_const t (y 1)
      | 2, _ =>
        change HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) s y i)
          ((Pi.single (2 : Fin 3) (1 : ℝ) : Vec3) i) t
        simp_rw [insertNth_two_eq]; fin_cases i
        · simpa using hasDerivAt_const t (y 0)
        · simpa using hasDerivAt_const t (y 1)
        · simpa using hasDerivAt_id' t
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi := hasFDerivAt_pi.mpr fun i => (h1 i).hasFDerivAt
    convert hpi using 1
    ext s
    simp
  exact hfderiv.comp_hasDerivAt t hline

private lemma integral_partial_unitCube {U : Set Vec3} {v : Vec3 → Vec3}
    (hU : IsOpen U) (hsub : closure unitCube ⊆ U) (hv : ContDiffOn ℝ 1 v U) (k : Fin 3) :
    ∫ x in unitCube, gradVec v x k k =
      (∫ y in unitSquare, v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k 1 y) k) -
      (∫ y in unitSquare, v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k 0 y) k) := by
  have hv_comp : ContDiffOn ℝ 1 (fun z : Vec3 => v z k) U :=
    (contDiff_coord k).comp_contDiffOn hv
  have hcont_g : ContinuousOn (fun z : Vec3 => gradVec v z k k) (closure unitCube) := by
    have hfd := (hv_comp.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).continuous.comp_continuousOn hfd
  have hcont_v : ContinuousOn (fun z : Vec3 => v z k) (closure unitCube) :=
    hv_comp.continuousOn.mono hsub
  have hcompact_cube : IsCompact (closure unitCube) := by
    rw [closure_unitCube]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hint_g : IntegrableOn (fun x : Vec3 => gradVec v x k k) unitCube volume :=
    (hcont_g.integrableOn_compact hcompact_cube).mono_set subset_closure
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
  have hpre : e.symm ⁻¹' unitCube = Ioo (0 : ℝ) 1 ×ˢ unitSquare := by
    ext ⟨t, y⟩
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y ∈ unitCube ↔
      t ∈ Ioo (0 : ℝ) 1 ∧ y ∈ unitSquare
    simp only [unitCube, unitSquare, Set.mem_pi, Set.mem_univ, true_imp_iff]
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      change (∀ i : Fin 3, Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) t y i ∈ Ioo 0 1) ↔
        t ∈ Ioo 0 1 ∧ ∀ j : Fin 2, y j ∈ Ioo 0 1
      rw [insertNth_zero_eq]; constructor
      · intro h; refine ⟨h 0, fun j => by fin_cases j; exact h 1; exact h 2⟩
      · rintro ⟨ht, hy⟩ i; fin_cases i; exact ht; exact hy 0; exact hy 1
    | 1, _ =>
      change (∀ i : Fin 3, Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) t y i ∈ Ioo 0 1) ↔
        t ∈ Ioo 0 1 ∧ ∀ j : Fin 2, y j ∈ Ioo 0 1
      rw [insertNth_one_eq]; constructor
      · intro h; refine ⟨h 1, fun j => by fin_cases j; exact h 0; exact h 2⟩
      · rintro ⟨ht, hy⟩ i; fin_cases i; exact hy 0; exact ht; exact hy 1
    | 2, _ =>
      change (∀ i : Fin 3, Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) t y i ∈ Ioo 0 1) ↔
        t ∈ Ioo 0 1 ∧ ∀ j : Fin 2, y j ∈ Ioo 0 1
      rw [insertNth_two_eq]; constructor
      · intro h; refine ⟨h 2, fun j => by fin_cases j; exact h 0; exact h 1⟩
      · rintro ⟨ht, hy⟩ i; fin_cases i; exact hy 0; exact hy 1; exact ht
  have hmeas_unitSquare : MeasurableSet unitSquare :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hchg : ∫ x in unitCube, gradVec v x k k =
      ∫ p in (Ioo (0 : ℝ) 1 ×ˢ unitSquare),
        gradVec v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k p.1 p.2) k k ∂(volume.prod volume) := by
    have h := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun x => gradVec v x k k) unitCube
    rw [hpre] at h
    exact h.symm
  have hint_prod : Integrable (fun p : ℝ × Vec2 =>
        gradVec v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k p.1 p.2) k k)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict unitSquare)) := by
    rw [Measure.prod_restrict, ← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding
      (f := fun x => gradVec v x k k) (s := unitCube)).mpr hint_g
  rw [hchg, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_prod]
  have hinner : ∀ y ∈ unitSquare,
      ∫ t in Ioo (0 : ℝ) 1, gradVec v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y) k k =
        v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k 1 y) k -
        v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k 0 y) k := by
    intro y hy
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) k)
          (gradVec v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y) k k) t := by
      intro t ht
      rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
      exact hasDerivAt_coord_insertNth hU hsub hv k hy ht
    have hcont_line : Continuous (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) := by
      rw [continuous_pi_iff]
      intro i
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change Continuous (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) s y i)
        simp_rw [insertNth_zero_eq]; fin_cases i
        · simpa using continuous_id'
        · simpa using continuous_const
        · simpa using continuous_const
      | 1, _ =>
        change Continuous (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) s y i)
        simp_rw [insertNth_one_eq]; fin_cases i
        · simpa using continuous_const
        · simpa using continuous_id'
        · simpa using continuous_const
      | 2, _ =>
        change Continuous (fun s : ℝ => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) s y i)
        simp_rw [insertNth_two_eq]; fin_cases i
        · simpa using continuous_const
        · simpa using continuous_const
        · simpa using continuous_id'
    have hint_t : IntervalIntegrable
        (fun t => gradVec v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k t y) k k) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]
      exact hcont_g.comp hcont_line.continuousOn fun t ht =>
        insertNth_mem_closure_unitCube k hy ht
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t
  rw [MeasureTheory.setIntegral_congr_fun hmeas_unitSquare hinner]
  have hint_face : ∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun y : Vec2 => v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) k)
        unitSquare volume := by
    intro s hs
    have hcont_y : Continuous (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) := by
      rw [continuous_pi_iff]
      intro i
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change Continuous (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) s y i)
        simp_rw [insertNth_zero_eq]; fin_cases i
        · simpa using continuous_const
        · simpa using continuous_apply 0
        · simpa using continuous_apply 1
      | 1, _ =>
        change Continuous (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) s y i)
        simp_rw [insertNth_one_eq]; fin_cases i
        · simpa using continuous_apply 0
        · simpa using continuous_const
        · simpa using continuous_apply 1
      | 2, _ =>
        change Continuous (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) s y i)
        simp_rw [insertNth_two_eq]; fin_cases i
        · simpa using continuous_apply 0
        · simpa using continuous_apply 1
        · simpa using continuous_const
    have hcompact_sq : IsCompact (closure unitSquare) := by
      rw [unitSquare, closure_pi_set]
      have : (Set.univ.pi fun _ : Fin 2 => closure (Ioo (0 : ℝ) 1)) =
          Set.univ.pi fun _ : Fin 2 => Icc (0 : ℝ) 1 := by
        ext y; simp [closure_Ioo (zero_ne_one' ℝ)]
      rw [this]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hsub_sq : MapsTo (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y)
        (closure unitSquare) (closure unitCube) := by
      intro y hy
      rw [unitSquare, closure_pi_set] at hy
      have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := by
        have := hy 0 (Set.mem_univ 0); rwa [closure_Ioo (zero_ne_one' ℝ)] at this
      have hy1 : y 1 ∈ Icc (0 : ℝ) 1 := by
        have := hy 1 (Set.mem_univ 1); rwa [closure_Ioo (zero_ne_one' ℝ)] at this
      rw [closure_unitCube]
      intro i _
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) s y i ∈ Icc 0 1
        rw [insertNth_zero_eq]; fin_cases i <;> assumption
      | 1, _ =>
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) s y i ∈ Icc 0 1
        rw [insertNth_one_eq]; fin_cases i <;> assumption
      | 2, _ =>
        change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) s y i ∈ Icc 0 1
        rw [insertNth_two_eq]; fin_cases i <;> assumption
    exact ((hcont_v.comp hcont_y.continuousOn hsub_sq).integrableOn_compact hcompact_sq).mono_set
      subset_closure
  exact MeasureTheory.integral_sub (hint_face 1 ⟨zero_le_one, le_rfl⟩)
    (hint_face 0 ⟨le_rfl, zero_le_one⟩)

private lemma cubeOutwardNormal_insertNth (k : Fin 3) (s : ℝ) (hs : s = 0 ∨ s = 1)
    {y : Vec2} (hy : y ∈ unitSquare) :
    cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) =
      (if s = 1 then (1 : ℝ) else -1) • Pi.single k 1 := by
  have hy0 := hy 0 (Set.mem_univ 0)
  have hy1 := hy 1 (Set.mem_univ 1)
  have hy0_ne0 : y 0 ≠ 0 := ne_of_gt hy0.1
  have hy0_ne1 : y 0 ≠ 1 := ne_of_lt hy0.2
  have hy1_ne0 : y 1 ≠ 0 := ne_of_gt hy1.1
  have hy1_ne1 : y 1 ≠ 1 := ne_of_lt hy1.2
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    rcases hs with rfl | rfl
    · change cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) 0 y) =
        (if (0 : ℝ) = 1 then (1 : ℝ) else -1) • Pi.single (0 : Fin 3) 1
      rw [insertNth_zero_eq]; ext i; fin_cases i <;> simp [cubeOutwardNormal, eX]
    · change cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) 1 y) =
        (if (1 : ℝ) = 1 then (1 : ℝ) else -1) • Pi.single (0 : Fin 3) 1
      rw [insertNth_zero_eq]; ext i; fin_cases i <;> simp [cubeOutwardNormal, eX]
  | 1, _ =>
    rcases hs with rfl | rfl
    · change cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) 0 y) =
        (if (0 : ℝ) = 1 then (1 : ℝ) else -1) • Pi.single (1 : Fin 3) 1
      rw [insertNth_one_eq]; ext i; fin_cases i <;> simp [cubeOutwardNormal, eY, hy0_ne0, hy0_ne1]
    · change cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) 1 y) =
        (if (1 : ℝ) = 1 then (1 : ℝ) else -1) • Pi.single (1 : Fin 3) 1
      rw [insertNth_one_eq]; ext i; fin_cases i <;> simp [cubeOutwardNormal, eY, hy0_ne0, hy0_ne1]
  | 2, _ =>
    rcases hs with rfl | rfl
    · change cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) 0 y) =
        (if (0 : ℝ) = 1 then (1 : ℝ) else -1) • Pi.single (2 : Fin 3) 1
      rw [insertNth_two_eq]; ext i; fin_cases i <;>
        simp [cubeOutwardNormal, eZ, hy0_ne0, hy0_ne1, hy1_ne0, hy1_ne1]
    · change cubeOutwardNormal (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) 1 y) =
        (if (1 : ℝ) = 1 then (1 : ℝ) else -1) • Pi.single (2 : Fin 3) 1
      rw [insertNth_two_eq]; ext i; fin_cases i <;>
        simp [cubeOutwardNormal, eZ, hy0_ne0, hy0_ne1, hy1_ne0, hy1_ne1]

private lemma measurable_insertNth (k : Fin 3) (s : ℝ) :
    Measurable (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) := by
  rw [measurable_pi_iff]
  intro i
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    change Measurable (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) s y i)
    simp_rw [insertNth_zero_eq]; fin_cases i
    · simp
    · simpa using measurable_pi_apply 0
    · simpa using measurable_pi_apply 1
  | 1, _ =>
    change Measurable (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (1 : Fin 3) s y i)
    simp_rw [insertNth_one_eq]; fin_cases i
    · simpa using measurable_pi_apply 0
    · simp
    · simpa using measurable_pi_apply 1
  | 2, _ =>
    change Measurable (fun y : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) s y i)
    simp_rw [insertNth_two_eq]; fin_cases i
    · simpa using measurable_pi_apply 0
    · simpa using measurable_pi_apply 1
    · simp

/-- Concrete non-vacuous compiled witness of `SatisfiesGaussGreen` (textbook `[OT-1]`),
`InMohrCoulombZero`, and positive bottom force `F(1) = p > 0` for nonzero constant isotropic
stress `σ(x) = p • I` (`p > 0`, `div σ = 0`) on the 3D unit square silo
`Ω = (0, 1)³ = siloDomain unitSquare 1`. -/
theorem witness_cube_gauss_green {φ p : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (hp : 0 < p) :
    let σ : Vec3 → Mat3 := fun _ => p • (1 : Mat3)
    let t_n : Vec3 → Vec3 := fun x => p • cubeOutwardNormal x
    SatisfiesGaussGreen (siloDomain unitSquare 1) unitCubeBoundaryMeasure σ (fun _ => 0) t_n ∧
    (∀ x, InMohrCoulombZero φ (σ x)) ∧
    bottomForce unitSquare 1 t_n = p := by
  intro σ t_n
  refine ⟨?_, fun _ => (witness_isotropic_mem_mc hφ hp).1, ?_⟩
  · intro U v hU hsub hv _ _ hint_bdy
    rw [← unitCube_eq_siloDomain] at hsub ⊢
    have hdiv0 : ∫ x in unitCube, dotProduct (v x) (0 : Vec3) = 0 := by simp
    rw [hdiv0, zero_add]
    have hfrob : ∀ x : Vec3, frobInner (gradVec v x) (σ x) =
        p * (gradVec v x 0 0 + gradVec v x 1 1 + gradVec v x 2 2) := by
      intro x
      unfold frobInner
      simp [σ, Fin.sum_univ_three]
      ring
    simp_rw [hfrob]
    rw [MeasureTheory.integral_const_mul]
    have hcont_k : ∀ k : Fin 3, IntegrableOn (fun x : Vec3 => gradVec v x k k) unitCube volume := by
      intro k
      have hv_comp : ContDiffOn ℝ 1 (fun z : Vec3 => v z k) U :=
        (contDiff_coord k).comp_contDiffOn hv
      have hfd := (hv_comp.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
      have hcg : ContinuousOn (fun z : Vec3 => gradVec v z k k) (closure unitCube) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).continuous.comp_continuousOn hfd
      have hcompact_cube : IsCompact (closure unitCube) := by
        rw [closure_unitCube]; exact isCompact_univ_pi fun _ => isCompact_Icc
      exact (hcg.integrableOn_compact hcompact_cube).mono_set subset_closure
    have hsum_int :
        (∫ x in unitCube, (gradVec v x 0 0 + gradVec v x 1 1 + gradVec v x 2 2)) =
        (∫ x in unitCube, gradVec v x 0 0) +
        (∫ x in unitCube, gradVec v x 1 1) +
        (∫ x in unitCube, gradVec v x 2 2) := by
      have h12 : IntegrableOn (fun x : Vec3 => gradVec v x 0 0 + gradVec v x 1 1) unitCube volume :=
        (hcont_k 0).add (hcont_k 1)
      rw [MeasureTheory.integral_add h12 (hcont_k 2),
        MeasureTheory.integral_add (hcont_k 0) (hcont_k 1)]
    rw [hsum_int,
      integral_partial_unitCube hU hsub hv 0,
      integral_partial_unitCube hU hsub hv 1,
      integral_partial_unitCube hU hsub hv 2]
    have hmeas_sq : MeasurableSet unitSquare := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hface_eval : ∀ (k : Fin 3) (s : ℝ) (hs : s = 0 ∨ s = 1),
        Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure k s) →
        ∫ x, dotProduct (v x) (t_n x) ∂cubeFaceMeasure k s =
          (if s = 1 then p else -p) *
            ∫ y in unitSquare, v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) k := by
      intro k s hs hint_f
      unfold cubeFaceMeasure at hint_f ⊢
      rw [MeasureTheory.integral_map (measurable_insertNth k s).aemeasurable hint_f.aestronglyMeasurable]
      have hcongr : ∀ y ∈ unitSquare,
          dotProduct (v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y))
            (t_n (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y)) =
            (if s = 1 then p else -p) * v (Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y) k := by
        intro y hy
        have hn := cubeOutwardNormal_insertNth k s hs hy
        simp only [t_n, hn, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
        split_ifs <;> ring
      rw [MeasureTheory.setIntegral_congr_fun hmeas_sq hcongr, MeasureTheory.integral_const_mul]
    have h12345 : Integrable (fun x => dotProduct (v x) (t_n x))
        (cubeFaceMeasure 0 1 + cubeFaceMeasure 0 0 + cubeFaceMeasure 1 1 +
          cubeFaceMeasure 1 0 + cubeFaceMeasure 2 1) := hint_bdy.left_of_add_measure
    have h1234 : Integrable (fun x => dotProduct (v x) (t_n x))
        (cubeFaceMeasure 0 1 + cubeFaceMeasure 0 0 + cubeFaceMeasure 1 1 +
          cubeFaceMeasure 1 0) := h12345.left_of_add_measure
    have h123 : Integrable (fun x => dotProduct (v x) (t_n x))
        (cubeFaceMeasure 0 1 + cubeFaceMeasure 0 0 + cubeFaceMeasure 1 1) :=
      h1234.left_of_add_measure
    have h12 : Integrable (fun x => dotProduct (v x) (t_n x))
        (cubeFaceMeasure 0 1 + cubeFaceMeasure 0 0) := h123.left_of_add_measure
    have h01 : Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure 0 1) :=
      h12.left_of_add_measure
    have h00 : Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure 0 0) :=
      h12.right_of_add_measure
    have h11 : Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure 1 1) :=
      h123.right_of_add_measure
    have h10 : Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure 1 0) :=
      h1234.right_of_add_measure
    have h21 : Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure 2 1) :=
      h12345.right_of_add_measure
    have h20 : Integrable (fun x => dotProduct (v x) (t_n x)) (cubeFaceMeasure 2 0) :=
      hint_bdy.right_of_add_measure
    unfold unitCubeBoundaryMeasure
    rw [MeasureTheory.integral_add_measure h12345 h20,
      MeasureTheory.integral_add_measure h1234 h21,
      MeasureTheory.integral_add_measure h123 h10,
      MeasureTheory.integral_add_measure h12 h11,
      MeasureTheory.integral_add_measure h01 h00]
    rw [hface_eval 0 1 (Or.inr rfl) h01, hface_eval 0 0 (Or.inl rfl) h00,
      hface_eval 1 1 (Or.inr rfl) h11, hface_eval 1 0 (Or.inl rfl) h10,
      hface_eval 2 1 (Or.inr rfl) h21, hface_eval 2 0 (Or.inl rfl) h20]
    norm_num
    ring
  · unfold bottomForce
    have hmeas_sq : MeasurableSet unitSquare := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hval : ∀ y ∈ unitSquare, t_n (mkVec3 y 1) 2 = p := by
      intro y hy
      have hmk : mkVec3 y 1 = Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) 1 y := by
        rw [insertNth_two_eq]; rfl
      rw [hmk]
      have hn := cubeOutwardNormal_insertNth 2 1 (Or.inr rfl) hy
      simp [t_n, hn]
    rw [MeasureTheory.setIntegral_congr_fun hmeas_sq hval, MeasureTheory.setIntegral_const]
    have hvol : volume.real unitSquare = 1 := by
      rw [Measure.real, unitSquare, MeasureTheory.volume_pi_pi]
      simp [Real.volume_Ioo]
    rw [hvol, smul_eq_mul, one_mul]

end GranularArching
