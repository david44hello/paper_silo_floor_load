-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloFloor
public import GranularArching.Theorems.SiloUpper
public import GranularArching.Theorems.Unification

/-!
# Theorem 5C (i)–(iii) for vertical silos and shear chimneys

The body force in Gauss–Green is the actual field `ρ(x) g e_z`. Its vertical test
integral is compared with the extremal constant-density integral. The local
cohesionless cone is enlarged to the cone at `φmax` before applying Lemma 3.
The wall hypotheses use the supplied effective friction bound on the trace.

Only the one-sided bounds needed for each comparison are imposed. The two
exponential tests allow a signed horizontal coefficient and include rate zero.
For sign `s`, the comparison bounds `s (F - L M)` from below. The choices
`(s, L, K)` are `(1, λ⁺, K₊)` for 1A, `(-1, -λ⁺, K₊)` for 2B and
`(-1, λ⁻, K₋)` for 2A and the chimney. The rate is always `2 L K`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching

/-- Integrability for the two Gauss–Green tests at signed coefficient `L` and
rate `a`. The horizontal body-force integrand vanishes identically. -/
structure SiloExpIntegrable (D : Set Vec2) (μ_perim : Measure Vec2) (H g : ℝ)
    (ρ : Vec3 → ℝ) (σ : Vec3 → Mat3) (t_n : Vec3 → Vec3) (L a : ℝ) : Prop where
  body : IntegrableOn (fun x => dotProduct (Real.exp (a * x 2) • eZ) ((ρ x * g) • eZ))
    (siloDomain D H) volume
  gradZ : IntegrableOn (fun x =>
    frobInner (gradVec (fun y => Real.exp (a * y 2) • eZ) x) (σ x)) (siloDomain D H) volume
  gradH : IntegrableOn (fun x =>
    frobInner (gradVec (fun y => (L * Real.exp (a * y 2)) • horizVec3 (horiz y)) x) (σ x))
    (siloDomain D H) volume
  bdyZ : Integrable (fun x => dotProduct (Real.exp (a * x 2) • eZ) (t_n x))
    (siloBoundaryMeasure D μ_perim H)
  bdyH : Integrable (fun x =>
    dotProduct ((L * Real.exp (a * x 2)) • horizVec3 (horiz x)) (t_n x))
    (siloBoundaryMeasure D μ_perim H)

variable {D : Set Vec2} {μ_perim : Measure Vec2} {H g Rmax φmax : ℝ}
  {ρ φ : Vec3 → ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}

private lemma silo_local_cone {θ : ℝ} {τ : Mat3}
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hθ : 0 < θ) (hle : θ ≤ φmax)
    (hτ : InMohrCoulombZero θ τ) : InMohrCoulombZero φmax τ := by
  have hloc : InMohrCoulomb θ 0 τ := by simpa [InMohrCoulomb] using hτ
  simpa [InMohrCoulomb] using
    theorem_5C_heterogeneous_cone_inclusion ⟨hθ, hle.trans_lt hφ.2⟩ hφ hle
      (pc := 0) (by simp) hloc

private lemma silo_ae_horizontal (hD : MeasurableSet D) :
    ∀ᵐ x ∂volume.restrict (siloDomain D H), horiz x ∈ D := by
  have hm : Measurable (horiz : Vec3 → Vec2) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · simpa [horiz] using measurable_pi_apply (0 : Fin 3)
    · simpa [horiz] using measurable_pi_apply (1 : Fin 3)
  have hs : MeasurableSet (siloDomain D H) :=
    (hD.preimage hm).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))).inter
       (measurableSet_lt (measurable_pi_apply (2 : Fin 3)) measurable_const))
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hx.1

private lemma silo_exp_integrable (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax) (a : ℝ) :
    IntegrableOn (fun x => Real.exp (a * x 2)) (siloDomain D H) volume := by
  have hc : Continuous (fun x : Vec3 => Real.exp (a * x 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply (2 : Fin 3)))
  have hbox : IsCompact (Icc (![-Rmax, -Rmax, 0] : Vec3) ![Rmax, Rmax, H]) := isCompact_Icc
  refine (hc.continuousOn.integrableOn_compact hbox).mono_set ?_
  intro x hx
  have hr := hdom (horiz x) hx.1
  have hxy : ∀ i : Fin 2, |x i.castSucc| ≤ Rmax := by
    intro i
    apply le_trans _ hr
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    fin_cases i <;> simp [vec2NormSq, horiz, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  obtain ⟨hx₀, hx₁⟩ := abs_le.mp (hxy 0)
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp (hxy 1)
  constructor
  · intro i
    fin_cases i
    · exact hx₀
    · exact hy₀
    · exact hx.2.1.le
  · intro i
    fin_cases i
    · exact hx₁
    · exact hy₁
    · exact hx.2.2.le

private lemma silo_integral_cmp {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f k : X → ℝ} {s : ℝ} (hf : Integrable f ν) (hk : Integrable k ν)
    (hle : ∀ᵐ x ∂ν, s * f x ≤ s * k x) :
    s * (∫ x, f x ∂ν) ≤ s * (∫ x, k x ∂ν) := by
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_ae (hf.const_mul s) (hk.const_mul s) hle

private lemma silo_body_cmp {s ρ₀ L a : ℝ}
    (hH : 0 < H) (hg : 0 ≤ g) (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), s * ρ₀ ≤ s * ρ x)
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n L a) :
    s * (ρ₀ * g * volume.real D * expQuotPos a H) ≤
      s * (∫ x in siloDomain D H, dotProduct (Real.exp (a * x 2) • eZ) ((ρ x * g) • eZ)) := by
  have he : Integrable (fun x => Real.exp (a * x 2)) (volume.restrict (siloDomain D H)) :=
    silo_exp_integrable hdom a
  rw [mul_assoc (ρ₀ * g), ← integral_siloDomain_exp hH.le hD hfin a, ← integral_const_mul (ρ₀ * g)]
  refine silo_integral_cmp (he.const_mul (ρ₀ * g)) hi.body ?_
  filter_upwards [hρ] with x hx
  simp [eZ, dotProduct, Fin.sum_univ_three]
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hg (Real.exp_pos (a * x 2)).le)]

private lemma silo_wall_cmp {s L a : ℝ}
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n L a)
    (hw : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let tr := t_n (mkVec3 pz.1 pz.2)
      s * tr 2 ≤ s * (L * dotProduct pz.1 (horiz tr))) :
    s * (∫ pz, dotProduct (Real.exp (a * mkVec3 pz.1 pz.2 2) • eZ) (t_n (mkVec3 pz.1 pz.2))
      ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H)))) ≤
    s * (∫ pz, dotProduct ((L * Real.exp (a * mkVec3 pz.1 pz.2 2)) •
      horizVec3 (horiz (mkVec3 pz.1 pz.2))) (t_n (mkVec3 pz.1 pz.2))
      ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H)))) := by
  have hz := hi.bdyZ.right_of_add_measure
  have hh := hi.bdyH.right_of_add_measure
  refine silo_integral_cmp
    ((integrable_map_measure hz.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hz)
    ((integrable_map_measure hh.aestronglyMeasurable measurable_mkVec3_prod.aemeasurable).mp hh) ?_
  filter_upwards [hw] with pz hp
  have hp' := mul_le_mul_of_nonneg_left hp (Real.exp_pos (a * pz.2)).le
  simp [mkVec3, eZ, horiz, horizVec3, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two] at hp' ⊢
  linarith only [hp']

private lemma silo_grad_cmp {s L K : ℝ}
    (hD : MeasurableSet D) (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hV : ∀ p : Vec2, vec2Norm p ≤ Rmax → ∀ τ : Mat3, InMohrCoulombZero φmax τ →
      s * L * (τ 0 0 + τ 1 1 + 2 * (L * K) * dotProduct p (horizShear τ) - 2 * K * τ 2 2) ≤ 0)
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n L (2 * L * K)) :
    let a := 2 * L * K
    s * (∫ x in siloDomain D H, frobInner
      (gradVec (fun y => (L * Real.exp (a * y 2)) • horizVec3 (horiz y)) x) (σ x)) ≤
    s * (∫ x in siloDomain D H, frobInner
      (gradVec (fun y => Real.exp (a * y 2) • eZ) x) (σ x)) := by
  intro a
  refine silo_integral_cmp hi.gradH hi.gradZ ?_
  filter_upwards [hMC, silo_ae_horizontal (H := H) hD] with x ⟨hx, hle, hσ⟩ hp
  have hv := hV _ (hdom _ hp) _ (silo_local_cone hφ hx hle hσ)
  rw [frobInner_gradVec_exp_horiz, frobInner_gradVec_exp_eZ]
  have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (a * x 2)).le hv
  dsimp [a] at h ⊢
  linarith only [h]

private lemma silo_exp_finish {s a H Q W Y : ℝ}
    (h : s * (Q + W * expQuotPos a H) ≤ s * (Real.exp (a * H) * Y)) :
    s * (Q * Real.exp (-a * H) + W * expQuot a H) ≤ s * Y := by
  have hc : Real.exp (a * H) * Real.exp (-a * H) = 1 := by
    rw [← Real.exp_add, show a * H + -a * H = 0 by ring, Real.exp_zero]
  have hq : expQuotPos a H * Real.exp (-a * H) = expQuot a H := by
    by_cases ha : a = 0
    · simp [ha, expQuotPos, expQuot]
    · simp only [expQuotPos, expQuot, ha, ↓reduceIte, div_mul_eq_mul_div, sub_mul, hc, one_mul]
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a * H)).le
  rw [mul_assoc s, add_mul, mul_assoc W, hq, mul_assoc s (Real.exp _ * Y),
    mul_right_comm (Real.exp _), hc, one_mul] at hh
  exact hh

/-- A positive sign gives the floor, a negative sign gives a ceiling. Taking
`L < 0` reverses the exponent and the sign of the bottom moment together. -/
private lemma silo_exp_comparison {s ρ₀ L K : ℝ}
    (hH : 0 < H) (hg : 0 ≤ g) (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hGG : SatisfiesGaussGreen (siloDomain D H) (siloBoundaryMeasure D μ_perim H)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), s * ρ₀ ≤ s * ρ x)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hw : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let tr := t_n (mkVec3 pz.1 pz.2)
      s * tr 2 ≤ s * (L * dotProduct pz.1 (horiz tr)))
    (hV : ∀ p : Vec2, vec2Norm p ≤ Rmax → ∀ τ : Mat3, InMohrCoulombZero φmax τ →
      s * L * (τ 0 0 + τ 1 1 + 2 * (L * K) * dotProduct p (horizShear τ) - 2 * K * τ 2 2) ≤ 0)
    (hM0 : topMoment D t_n = 0)
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n L (2 * L * K)) :
    let a := 2 * L * K
    s * (topSurcharge D t_n * Real.exp (-a * H) + ρ₀ * g * volume.real D * expQuot a H) ≤
      s * (bottomForce D H t_n - L * bottomMoment D H t_n) := by
  intro a
  have hz := hGG univ _ isOpen_univ (subset_univ _) (contDiffOn_exp_eZ a univ)
    hi.body hi.gradZ hi.bdyZ
  have hzero : (fun x : Vec3 =>
      dotProduct ((L * Real.exp (a * x 2)) • horizVec3 (horiz x)) ((ρ x * g) • eZ)) =
      fun _ => 0 := by
    ext x
    simp [eZ, horizVec3, dotProduct, Fin.sum_univ_three]
  have hh := hGG univ _ isOpen_univ (subset_univ _) (contDiffOn_exp_horiz L a univ)
    (by rw [hzero]; exact integrableOn_zero) hi.gradH hi.bdyH
  rw [integral_siloBoundaryMeasure hi.bdyZ.aestronglyMeasurable hi.bdyZ] at hz
  rw [hzero, integral_zero, zero_add,
    integral_siloBoundaryMeasure hi.bdyH.aestronglyMeasurable hi.bdyH] at hh
  have hz₀ : (∫ p in D, dotProduct (Real.exp (a * mkVec3 p 0 2) • eZ) (t_n (mkVec3 p 0))) =
      -topSurcharge D t_n := by
    unfold topSurcharge
    rw [← integral_neg]
    refine setIntegral_congr_fun hD fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hzH : (∫ p in D, dotProduct (Real.exp (a * mkVec3 p H 2) • eZ) (t_n (mkVec3 p H))) =
      Real.exp (a * H) * bottomForce D H t_n := by
    unfold bottomForce
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD fun p _ => ?_
    simp [mkVec3, eZ, dotProduct, Fin.sum_univ_three]
  have hh₀ : (∫ p in D, dotProduct ((L * Real.exp (a * mkVec3 p 0 2)) •
      horizVec3 (horiz (mkVec3 p 0))) (t_n (mkVec3 p 0))) = -L * topMoment D t_n := by
    unfold topMoment
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  have hhH : (∫ p in D, dotProduct ((L * Real.exp (a * mkVec3 p H 2)) •
      horizVec3 (horiz (mkVec3 p H))) (t_n (mkVec3 p H))) =
      L * Real.exp (a * H) * bottomMoment D H t_n := by
    unfold bottomMoment
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD fun p _ => ?_
    simp [mkVec3, horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  rw [hz₀, hzH] at hz
  rw [hh₀, hhH, hM0, mul_zero, zero_add] at hh
  have hb := silo_body_cmp hH hg hD hfin hdom hρ hi
  have hwall := silo_wall_cmp hi hw
  have hgrad := silo_grad_cmp hD hdom hφ hMC hV hi
  apply silo_exp_finish
  linarith only [congrArg (s * ·) hz, congrArg (s * ·) hh, hb, hwall, hgrad]

/-! ## Wall cone and the two choices of spectral threshold -/

variable {μ : Vec3 → ℝ} {nWall : Vec2 → Vec2} {μmax μmin Hsup lamD : ℝ}

/-- Local effective wall friction `μ` and the corner bounds evaluated at a
uniform upper bound `μmax`. The latter may be the capped value in Theorem 2B. -/
def SiloWallConeBound (μ_perim : Measure Vec2) (H : ℝ) (nWall : Vec2 → Vec2)
    (t_n : Vec3 → Vec3) (μ : Vec3 → ℝ) (μmax lamD : ℝ) : Prop :=
  ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
    let x := mkVec3 pz.1 pz.2
    let n := nWall pz.1
    let t := horizTangent n
    let σnn := dotProduct n (horiz (t_n x))
    let σnt := dotProduct t (horiz (t_n x))
    let h := dotProduct pz.1 n
    let lever := dotProduct pz.1 t
    vec2NormSq n = 1 ∧ 0 ≤ σnn ∧ 0 ≤ μ x ∧ μ x ≤ μmax ∧
      Real.sqrt ((t_n x 2) ^ 2 + σnt ^ 2) ≤ μ x * σnn ∧
      μmax * |lever| < h ∧ μmax / Real.sqrt (h ^ 2 - μmax ^ 2 * lever ^ 2) ≤ lamD

private lemma silo_wall_decomp (p n v : Vec2) (hn : vec2NormSq n = 1) :
    dotProduct p v = dotProduct p n * dotProduct n v +
      dotProduct p (horizTangent n) * dotProduct (horizTangent n) v := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using hn
  simp only [dotProduct, horizTangent, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(p 0 * v 0 + p 1 * v 1) * hn'

private lemma silo_wall_abs (hWall : SiloWallConeBound μ_perim H nWall t_n μ μmax lamD) :
    ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let tr := t_n (mkVec3 pz.1 pz.2)
      |tr 2| ≤ lamD * dotProduct pz.1 (horiz tr) := by
  filter_upwards [hWall] with pz ⟨hn, hnn, hμ, hle, hcone, hcorner, hfactor⟩
  have hmax := hcone.trans (mul_le_mul_of_nonneg_right hle hnn)
  have hw := lemma_4_wall_cone_general (hμ.trans hle) hnn hmax hcorner
  dsimp only
  rw [silo_wall_decomp _ _ _ hn]
  refine hw.trans (mul_le_mul_of_nonneg_right hfactor ?_)
  let lever := dotProduct pz.1 (horizTangent (nWall pz.1))
  let tr := t_n (mkVec3 pz.1 pz.2)
  let nt := dotProduct (horizTangent (nWall pz.1)) (horiz tr)
  have ht : |nt| ≤ Real.sqrt ((tr 2) ^ 2 + nt ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hl := neg_le_abs (lever * nt)
  rw [abs_mul] at hl
  have ht' := mul_le_mul_of_nonneg_left (ht.trans hmax) (abs_nonneg lever)
  have hc := mul_le_mul_of_nonneg_right hcorner.le hnn
  dsimp [lever, nt, tr] at hl ht'
  linarith only [hl, ht', hc]

private lemma silo_virial_plus {s L : ℝ}
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hR : 0 ≤ Rmax)
    (habs : |L| = lamD) (hs : 0 ≤ s * L) (hη : lamD * Rmax < 1 / Real.tan φmax) :
    let K := K_plus φmax (lamD * Rmax)
    ∀ p : Vec2, vec2Norm p ≤ Rmax → ∀ τ : Mat3, InMohrCoulombZero φmax τ →
      s * L * (τ 0 0 + τ 1 1 + 2 * (L * K) * dotProduct p (horizShear τ) - 2 * K * τ 2 2) ≤ 0 := by
  intro K p hp τ hτ
  have hl := (abs_nonneg L).trans_eq habs
  have hK : 0 < K := K_plus_pos hφ (mul_nonneg hl hR) hη
  have hA := (lemma_3_upper hφ (mul_nonneg hl hR) hK).mpr ⟨hη, le_rfl⟩
  refine mul_nonpos_of_nonneg_of_nonpos hs (horiz_virial_le_zero hφ hA hτ ?_)
  rw [abs_mul, habs, abs_of_pos hK, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hl) hK.le

private lemma silo_virial_minus
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hR : 0 ≤ Rmax) (hl : 0 ≤ lamD) :
    let K := K_minus φmax (lamD * Rmax)
    ∀ p : Vec2, vec2Norm p ≤ Rmax → ∀ τ : Mat3, InMohrCoulombZero φmax τ →
      (-1) * lamD * (τ 0 0 + τ 1 1 + 2 * (lamD * K) * dotProduct p (horizShear τ) -
        2 * K * τ 2 2) ≤ 0 := by
  intro K p hp τ hτ
  have hK : 0 < K := K_minus_pos hφ
  have hA := (lemma_3_lower hφ (mul_nonneg hl hR) hK).mpr le_rfl
  refine mul_nonpos_of_nonpos_of_nonneg (by simpa using hl) (horiz_virial_ge_zero hφ hA hτ ?_)
  rw [abs_of_nonneg (mul_nonneg hl hK.le), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hl) hK.le

/-! ## Theorem 5C (i) and (ii) -/

/-- **Theorem 5C (i), Theorem 1A.** Arbitrary wall shear, with the corner
and spectral conditions imposed at the upper friction bounds. -/
theorem theorem_5C_silo_virial_floor {ρmin : ℝ}
    (hH : 0 < H) (hg : 0 ≤ g) (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hl : 0 ≤ lamD) (hR : 0 ≤ Rmax) (hη : lamD * Rmax < 1 / Real.tan φmax)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain D H) (siloBoundaryMeasure D μ_perim H)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρmin ≤ ρ x)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hWall : SiloWallConeBound μ_perim H nWall t_n μ μmax lamD)
    (hM0 : topMoment D t_n = 0)
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n lamD
      (2 * lamD * K_plus φmax (lamD * Rmax))) :
    let α := 2 * lamD * K_plus φmax (lamD * Rmax)
    bottomForce D H t_n - lamD * bottomMoment D H t_n ≥
      topSurcharge D t_n * Real.exp (-α * H) + ρmin * g * volume.real D * expQuot α H := by
  have hv := silo_virial_plus (s := 1) hφ hR (abs_of_nonneg hl) (by simpa using hl) hη
  have hw : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let tr := t_n (mkVec3 pz.1 pz.2)
      1 * tr 2 ≤ 1 * (lamD * dotProduct pz.1 (horiz tr)) := by
    filter_upwards [silo_wall_abs hWall] with pz hp
    simp only [one_mul]
    exact (le_abs_self _).trans hp
  simpa only [one_mul] using silo_exp_comparison (ρ₀ := ρmin) hH hg hD hfin hdom hφ
    hGG (by simpa only [one_mul] using hρ) hMC hw hv hM0 hi

/-- **Theorem 5C (ii), Theorem 2B.** The reverse-Janssen ceiling uses the
upper density and friction bounds and retains the positive bottom moment term. -/
theorem theorem_5C_silo_reverse_janssen {ρmax : ℝ}
    (hH : 0 < H) (hg : 0 ≤ g) (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hl : 0 ≤ lamD) (hR : 0 ≤ Rmax) (hη : lamD * Rmax < 1 / Real.tan φmax)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain D H) (siloBoundaryMeasure D μ_perim H)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρ x ≤ ρmax)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hWall : SiloWallConeBound μ_perim H nWall t_n μ μmax lamD)
    (hM0 : topMoment D t_n = 0)
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n (-lamD)
      (-(2 * lamD * K_plus φmax (lamD * Rmax)))) :
    let α := 2 * lamD * K_plus φmax (lamD * Rmax)
    bottomForce D H t_n + lamD * bottomMoment D H t_n ≤
      topSurcharge D t_n * Real.exp (α * H) + ρmax * g * volume.real D * expQuotPos α H := by
  intro α
  have habs : |-lamD| = lamD := by rw [abs_neg, abs_of_nonneg hl]
  have hv := silo_virial_plus (s := -1) hφ hR habs (by simpa using hl) hη
  have hw : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let tr := t_n (mkVec3 pz.1 pz.2)
      (-1) * tr 2 ≤ (-1) * (-lamD * dotProduct pz.1 (horiz tr)) := by
    filter_upwards [silo_wall_abs hWall] with pz hp
    simp only [neg_mul, one_mul, neg_neg]
    exact (neg_le_abs _).trans hp
  have ha : 2 * -lamD * K_plus φmax (lamD * Rmax) = -α := by dsimp [α]; ring
  have h := silo_exp_comparison (ρ₀ := ρmax) hH hg hD hfin hdom hφ hGG
    (by simpa only [neg_one_mul, neg_le_neg_iff] using hρ) hMC hw hv hM0 (by rwa [ha])
  have hq : expQuot (-α) H = expQuotPos α H := by
    rw [← integral_exp_neg_Ioo (-α) H hH.le, ← integral_exp_Ioo α H hH.le, neg_neg]
  simpa only [ha, neg_neg, hq, neg_mul, one_mul, neg_le_neg_iff, sub_neg_eq_add] using h

/-- Rough-floor elimination of the moment for the reverse ceiling. For the
other signs use `theorem_1A_rough_floor` and `theorem_2A_rough_envelope`. -/
theorem theorem_5C_silo_reverse_rough {F M U μb : ℝ}
    (hl : 0 ≤ lamD) (hsub : lamD * Rmax * μb < 1)
    (hrev : F + lamD * M ≤ U) (hM : |M| ≤ μb * Rmax * F) :
    F ≤ (1 / (1 - lamD * Rmax * μb)) * U := by
  rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hsub)]
  linarith only [hrev, mul_le_mul_of_nonneg_left ((neg_le_abs M).trans hM) hl]

/-! ## Theorem 5C (iii) -/

/-- Mobilized slip inside the local three-dimensional wall cone. The support
function has only an upper bound and may be negative on parts of the wall. -/
def SiloMobilizedWall (μ_perim : Measure Vec2) (H : ℝ) (nWall : Vec2 → Vec2)
    (t_n : Vec3 → Vec3) (μ : Vec3 → ℝ) (μmin Hsup : ℝ) : Prop :=
  ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
    let x := mkVec3 pz.1 pz.2
    let n := nWall pz.1
    let σnn := dotProduct n (horiz (t_n x))
    let σnt := dotProduct (horizTangent n) (horiz (t_n x))
    vec2NormSq n = 1 ∧ 0 ≤ σnn ∧ μmin ≤ μ x ∧
      Real.sqrt ((t_n x 2) ^ 2 + σnt ^ 2) ≤ μ x * σnn ∧
      t_n x 2 = μ x * σnn ∧ dotProduct pz.1 n ≤ Hsup

private lemma silo_wall_mobilized (hμ : 0 ≤ μmin) (hs : 0 < Hsup)
    (hWall : SiloMobilizedWall μ_perim H nWall t_n μ μmin Hsup) :
    ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let tr := t_n (mkVec3 pz.1 pz.2)
      (-1) * tr 2 ≤ (-1) * (μmin / Hsup * dotProduct pz.1 (horiz tr)) := by
  filter_upwards [hWall] with pz ⟨hn, hnn, hle, hcone, hmob, hh⟩
  have hnt := (lemma_4_wall_cone_mobilized (t := dotProduct pz.1 (horizTangent (nWall pz.1)))
    (hμ.trans hle) hnn hcone hmob hh).1
  simp only [neg_one_mul, neg_le_neg_iff]
  rw [silo_wall_decomp _ _ _ hn, hnt, mul_zero, add_zero, ← mul_assoc, hmob]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hle) hnn
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  exact mul_le_mul_of_nonneg_left hh hμ

/-- **Theorem 5C (iii), Theorem 2A.** Local slip with lower bound `μmin ≥ 0`
and arbitrary bounded cross-section. No division by `μmin` is needed. -/
theorem theorem_5C_silo_mobilized_envelope {ρmax : ℝ}
    (hH : 0 < H) (hg : 0 ≤ g) (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hμ : 0 ≤ μmin) (hs : 0 < Hsup) (hR : 0 ≤ Rmax)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain D H) (siloBoundaryMeasure D μ_perim H)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρ x ≤ ρmax)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hWall : SiloMobilizedWall μ_perim H nWall t_n μ μmin Hsup)
    (hM0 : topMoment D t_n = 0)
    (hi : SiloExpIntegrable D μ_perim H g ρ σ t_n (μmin / Hsup)
      (2 * (μmin / Hsup) * K_minus φmax (μmin / Hsup * Rmax))) :
    let L := μmin / Hsup
    let β := 2 * L * K_minus φmax (L * Rmax)
    bottomForce D H t_n - L * bottomMoment D H t_n ≤
      topSurcharge D t_n * Real.exp (-β * H) + ρmax * g * volume.real D * expQuot β H := by
  have hv := silo_virial_minus hφ hR (div_nonneg hμ hs.le)
  have hw := silo_wall_mobilized hμ hs hWall
  simpa only [neg_one_mul, neg_le_neg_iff] using
    silo_exp_comparison (ρ₀ := ρmax) hH hg hD hfin hdom hφ hGG
      (by simpa only [neg_one_mul, neg_le_neg_iff] using hρ) hMC hw hv hM0 hi

/-- **Theorem 5C (iii), zero lower bound on mobilization.** Vertical balance
alone gives the linear ceiling, even if the local coefficient is positive on
part of the wall. No cone or top-moment hypothesis is needed here. -/
theorem theorem_5C_silo_mobilized_zero {ρmax : ℝ}
    (hH : 0 < H) (hg : 0 ≤ g)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hdom : ∀ p ∈ D, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain D H) (siloBoundaryMeasure D μ_perim H)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρ x ≤ ρmax)
    (hWall : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let x := mkVec3 pz.1 pz.2
      let σnn := dotProduct (nWall pz.1) (horiz (t_n x))
      0 ≤ σnn ∧ 0 ≤ μ x ∧ t_n x 2 = μ x * σnn)
    (hi : IntegrableOn (fun x => ρ x * g) (siloDomain D H) volume)
    (hb : Integrable (fun x => t_n x 2) (siloBoundaryMeasure D μ_perim H)) :
    bottomForce D H t_n ≤ topSurcharge D t_n + ρmax * g * volume.real D * H := by
  have hz (v : Vec3) : dotProduct eZ v = v 2 := by simp [eZ, dotProduct, Fin.sum_univ_three]
  have hbody (x : Vec3) : dotProduct eZ ((ρ x * g) • eZ) = ρ x * g := by
    rw [hz]
    simp [eZ]
  have h := hGG univ (fun _ => eZ) isOpen_univ (subset_univ _) contDiffOn_const
    (by simpa only [hbody] using hi)
    (by simp only [gradVec_const, frobInner_zero_left]; exact integrableOn_zero)
    (by simpa only [hz] using hb)
  simp only [hbody, gradVec_const, frobInner_zero_left, integral_zero, add_zero, hz] at h
  rw [integral_siloBoundaryMeasure hb.aestronglyMeasurable hb] at h
  have hw : 0 ≤ ∫ pz, t_n (mkVec3 pz.1 pz.2) 2
      ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hWall] with pz ⟨hnn, hμ, hmob⟩
    rw [hmob]
    exact mul_nonneg hμ hnn
  have he : Integrable (fun x => Real.exp (0 * x 2)) (volume.restrict (siloDomain D H)) :=
    silo_exp_integrable hdom 0
  have hweight : (∫ x in siloDomain D H, ρ x * g) ≤ ρmax * g * volume.real D * H := by
    calc
      _ ≤ ∫ x in siloDomain D H, ρmax * g * Real.exp (0 * x 2) := by
        refine integral_mono_ae hi (he.const_mul (ρmax * g)) ?_
        filter_upwards [hρ] with x hx
        simpa using mul_le_mul_of_nonneg_right hx hg
      _ = _ := by
        rw [integral_const_mul, integral_siloDomain_exp hH.le hD hfin]
        simp [expQuotPos, mul_assoc]
  unfold bottomForce topSurcharge
  rw [integral_neg]
  linarith only [h, hw, hweight]

/-- **Theorem 5C (iii), Theorem 5A.** A vertical shear chimney over a trapdoor
with local mobilization `μmob(x)` and zero horizontal tangential traction. -/
theorem theorem_5C_trapdoor_chimney_ceiling {B : Set Vec2} {ρmax μmobMin : ℝ}
    {μmob : Vec3 → ℝ}
    (hH : 0 < H) (hg : 0 ≤ g) (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hμ : 0 ≤ μmobMin) (hs : 0 < Hsup) (hR : 0 ≤ Rmax)
    (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) (hdom : ∀ p ∈ B, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain B H) (siloBoundaryMeasure B μ_perim H)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain B H), ρ x ≤ ρmax)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain B H),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hChimney : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let x := mkVec3 pz.1 pz.2
      let n := nWall pz.1
      let σnn := dotProduct n (horiz (t_n x))
      vec2NormSq n = 1 ∧ 0 ≤ σnn ∧ μmobMin ≤ μmob x ∧
        t_n x 2 = μmob x * σnn ∧ dotProduct (horizTangent n) (horiz (t_n x)) = 0 ∧
        dotProduct pz.1 n ≤ Hsup)
    (hM0 : topMoment B t_n = 0)
    (hi : SiloExpIntegrable B μ_perim H g ρ σ t_n (μmobMin / Hsup)
      (2 * (μmobMin / Hsup) * K_minus φmax (μmobMin / Hsup * Rmax))) :
    let L := μmobMin / Hsup
    let β := 2 * L * K_minus φmax (L * Rmax)
    bottomForce B H t_n - L * bottomMoment B H t_n ≤
      topSurcharge B t_n * Real.exp (-β * H) + ρmax * g * volume.real B * expQuot β H := by
  have hw : SiloMobilizedWall μ_perim H nWall t_n μmob μmobMin Hsup := by
    filter_upwards [hChimney] with pz ⟨hn, hnn, hle, hmob, hnt, hh⟩
    refine ⟨hn, hnn, hle, ?_, hmob, hh⟩
    rw [hmob, hnt, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Real.sqrt_sq (mul_nonneg (hμ.trans hle) hnn)]
  exact theorem_5C_silo_mobilized_envelope hH hg hφ hμ hs hR hB hfin hdom hGG hρ hMC hw hM0 hi

end GranularArching
