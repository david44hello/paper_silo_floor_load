-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Hopper
public import GranularArching.Theorems.Unification
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Theorem 5C(i) and (iii) for conical hoppers

Subtract the radial test from the vertical test in the variable-density balance.
Relative to a constant reference density the three corrections come from the
weighted density difference, wall traction and interior stress. Their signs give
the two power laws, with the outlet moment retained in both.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

set_option autoImplicit false

namespace GranularArching
namespace VariableHopper

variable {Z0 H α : ℝ} {μWall : Measure Vec3}

private abbrev boundary (Z0 H α : ℝ) (μWall : Measure Vec3) :=
  siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
    siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall

private lemma measurable_sq : Measurable vec2NormSq := by
  unfold vec2NormSq dotProduct
  simp only [Fin.sum_univ_two]
  fun_prop

private lemma measurable_disk (R : ℝ) : MeasurableSet (disk2 R) :=
  measurableSet_lt measurable_sq measurable_const

private lemma measurable_hopper (Z0 H α : ℝ) : MeasurableSet (hopperDomain Z0 H α) := by
  have hz : Measurable (fun x : Vec3 => x 2) := measurable_pi_apply 2
  have hr : Measurable (fun x : Vec3 => vec2NormSq (horiz x)) := by
    simp only [vec2NormSq, dotProduct, horiz, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hR : Measurable (fun x : Vec3 => hopperRadius Z0 α (x 2) ^ 2) :=
    ((measurable_const.sub hz).mul measurable_const).pow_const 2
  exact (measurableSet_lt measurable_const hz).inter
    ((measurableSet_lt hz measurable_const).inter (measurableSet_lt hr hR))

/- A single compact box controls the two tests on the volume and on all three faces. -/
private def box (Z0 H α : ℝ) : Set Vec3 :=
  let R := hopperRadius Z0 α 0
  Icc ![-R, -R, 0] ![R, R, H]

private lemma box_below_apex (α : ℝ) (hHZ : H < Z0) :
    box Z0 H α ⊆ {x : Vec3 | x 2 < Z0} :=
  fun _ hx => lt_of_le_of_lt (hx.2 2) hHZ

private lemma horiz_cap (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

private lemma mem_box (ht : 0 < Real.tan α) {x : Vec3} (hz : x 2 ∈ Icc 0 H)
    (hr : vec2NormSq (horiz x) ≤ hopperRadius Z0 α (x 2) ^ 2) (hHZ : H < Z0) :
    x ∈ box Z0 H α := by
  let R := hopperRadius Z0 α 0
  have hR : 0 ≤ hopperRadius Z0 α (x 2) := mul_nonneg (sub_nonneg.mpr (hz.2.trans hHZ.le)) ht.le
  have hle : hopperRadius Z0 α (x 2) ≤ R :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hz.1 Z0) ht.le
  have hsq := hr.trans (pow_le_pow_left₀ hR hle 2)
  simp only [vec2NormSq, dotProduct, horiz, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← sq] at hsq
  have h0 : |x 0| ≤ R := by nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
  have h1 : |x 1| ≤ R := by nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
  constructor
  · intro i
    fin_cases i
    · exact (abs_le.mp h0).1
    · exact (abs_le.mp h1).1
    · exact hz.1
  · intro i
    fin_cases i
    · exact (abs_le.mp h0).2
    · exact (abs_le.mp h1).2
    · exact hz.2

private lemma volume_subset_box (hHZ : H < Z0) (ht : 0 < Real.tan α) :
    hopperDomain Z0 H α ⊆ box Z0 H α :=
  fun _ hx => mem_box ht ⟨hx.1.le, hx.2.1.le⟩ hx.2.2.le hHZ

private lemma boundary_mem_box (hH : 0 < H) (hHZ : H < Z0) (ht : 0 < Real.tan α)
    (hWall : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2)) :
    ∀ᵐ x ∂boundary Z0 H α μWall, x ∈ box Z0 H α := by
  have hcap (z : ℝ) (hz : z ∈ Icc 0 H) :
      ∀ᵐ x ∂siloBotMeasure (disk2 (hopperRadius Z0 α z)) z, x ∈ box Z0 H α := by
    refine (ae_map_iff (measurable_mkVec3_const z).aemeasurable
      (show MeasurableSet (box Z0 H α) from measurableSet_Icc)).mpr ?_
    filter_upwards [ae_restrict_mem (measurable_disk _)] with p hp
    apply mem_box ht hz _ hHZ
    rw [horiz_cap]
    exact le_of_lt hp
  refine ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr
    ⟨hcap 0 ⟨le_rfl, hH.le⟩, hcap H ⟨hH.le, le_rfl⟩⟩, ?_⟩
  filter_upwards [hWall] with x hx
  apply mem_box ht hx.1 _ hHZ
  rw [← hx.2, vec2Norm, Real.sq_sqrt (vec2NormSq_nonneg _)]

private lemma integrable_tests {v : Vec3 → Vec3} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hHZ : H < Z0) (ht : 0 < Real.tan α)
    (hb : ∀ᵐ x ∂boundary Z0 H α μWall, x ∈ box Z0 H α)
    (hσ : ∀ i j, IntegrableOn (fun x => σ x i j) (hopperDomain Z0 H α) volume)
    (htn : ∀ i, Integrable (fun x => t_n x i) (boundary Z0 H α μWall))
    (hv : ContDiffOn ℝ 1 v {x | x 2 < Z0}) :
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) (hopperDomain Z0 H α) volume ∧
    Integrable (fun x => dotProduct (v x) (t_n x)) (boundary Z0 H α μWall) := by
  have hK : IsCompact (box Z0 H α) := isCompact_Icc
  have hsub := box_below_apex α hHZ
  have hU : IsOpen {x : Vec3 | x 2 < Z0} := isOpen_lt (continuous_apply 2) continuous_const
  constructor
  · unfold IntegrableOn frobInner
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hd : ContinuousOn (fun x => gradVec v x i j) (box Z0 H α) :=
      (((contDiffOn_pi.mp hv i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        continuousOn_const).mono hsub
    exact IntegrableOn.continuousOn_mul_of_subset hd (hσ i j) hK
      (measurable_hopper _ _ _) (volume_subset_box hHZ ht)
  · unfold dotProduct
    refine integrable_finsetSum _ fun i _ => ?_
    have hi := htn i
    rw [← Measure.restrict_eq_self_of_ae_mem hb] at hi ⊢
    exact IntegrableOn.continuousOn_mul (((contDiffOn_pi.mp hv i).continuousOn).mono hsub) hi hK

/-! ## Weighted vertical and radial tests -/

private def vertical (Z0 m : ℝ) (x : Vec3) : Vec3 :=
  (Z0 - x 2) ^ (-m) • eZ

private def radial (Z0 α δ m : ℝ) (x : Vec3) : Vec3 :=
  (muHop α δ / Real.tan α * (Z0 - x 2) ^ (-(m + 1))) • horizVec3 (horiz x)

private def wallDiff (Z0 α δ m : ℝ) (t_n : Vec3 → Vec3) (x : Vec3) :=
  dotProduct (radial Z0 α δ m x) (t_n x) - dotProduct (vertical Z0 m x) (t_n x)

private def gradDiff (Z0 α δ m : ℝ) (σ : Vec3 → Mat3) (x : Vec3) :=
  frobInner (gradVec (radial Z0 α δ m) x) (σ x) -
    frobInner (gradVec (vertical Z0 m) x) (σ x)

private lemma vertical_dot (Z0 m : ℝ) (x t : Vec3) :
    dotProduct (vertical Z0 m x) t = (Z0 - x 2) ^ (-m) * t 2 := by
  simp [vertical, eZ, dotProduct, Fin.sum_univ_three]

private lemma radial_dot {x : Vec3} (hx : x 2 < Z0) (ht : 0 < Real.tan α)
    (δ m : ℝ) (t : Vec3) :
    dotProduct (radial Z0 α δ m x) t =
      (Z0 - x 2) ^ (-m) * (muHop α δ / hopperRadius Z0 α (x 2)) *
        dotProduct (horiz x) (horiz t) := by
  have hs := sub_pos.mpr hx
  have hdot : dotProduct (horizVec3 (horiz x)) t = dotProduct (horiz x) (horiz t) := by
    simp [horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  unfold radial hopperRadius
  rw [smul_dotProduct, smul_eq_mul, hdot, show -(m + 1) = -m + (-1) by ring,
    Real.rpow_add hs, Real.rpow_neg_one]
  field_simp [ht.ne', hs.ne']

variable {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3} {ρ : Vec3 → ℝ} {g δ m : ℝ}

private lemma vertical_cap {D : Set Vec2} {z : ℝ}
    (hi : Integrable (fun x => dotProduct (vertical Z0 m x) (t_n x)) (siloBotMeasure D z)) :
    (∫ x, dotProduct (vertical Z0 m x) (t_n x) ∂siloBotMeasure D z) =
      (Z0 - z) ^ (-m) * bottomForce D z t_n := by
  unfold siloBotMeasure at hi ⊢
  unfold bottomForce
  rw [integral_map (measurable_mkVec3_const z).aemeasurable hi.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => vertical_dot Z0 m (mkVec3 p z) _)

private lemma radial_cap {D : Set Vec2} {z : ℝ} (hz : z < Z0) (ht : 0 < Real.tan α)
    (hi : Integrable (fun x => dotProduct (radial Z0 α δ m x) (t_n x)) (siloBotMeasure D z)) :
    (∫ x, dotProduct (radial Z0 α δ m x) (t_n x) ∂siloBotMeasure D z) =
      (Z0 - z) ^ (-m) * (muHop α δ / hopperRadius Z0 α z) * bottomMoment D z t_n := by
  unfold siloBotMeasure at hi ⊢
  unfold bottomMoment
  rw [integral_map (measurable_mkVec3_const z).aemeasurable hi.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [radial_dot (x := mkVec3 p z) hz ht, horiz_cap]
  rfl

private lemma div_vertical (Z0 m g : ℝ) (ρ : Vec3 → ℝ) :
    (fun x => dotProduct (vertical Z0 m x) ((ρ x * g) • eZ)) =
      fun x => (Z0 - x 2) ^ (-m) * (ρ x * g) := by
  funext x
  rw [vertical_dot]
  simp [eZ]

private lemma div_radial (Z0 α δ m g : ℝ) (ρ : Vec3 → ℝ) :
    (fun x => dotProduct (radial Z0 α δ m x) ((ρ x * g) • eZ)) = fun _ => 0 := by
  funext x
  simp [radial, horizVec3, eZ, dotProduct, Fin.sum_univ_three]

private lemma integrable_weighted (hHZ : H < Z0) (ht : 0 < Real.tan α)
    (m g : ℝ) (hρ : IntegrableOn ρ (hopperDomain Z0 H α) volume) :
    IntegrableOn (fun x => (Z0 - x 2) ^ (-m) * (ρ x * g)) (hopperDomain Z0 H α) volume := by
  have hc : ContinuousOn (fun x : Vec3 => (Z0 - x 2) ^ (-m)) (box Z0 H α) := by
    have hv := contDiffOn_pi.mp (contDiffOn_hopper_eZ Z0 m) 2
    simpa [eZ] using hv.continuousOn.mono (box_below_apex α hHZ)
  exact IntegrableOn.continuousOn_mul_of_subset hc (hρ.mul_const g) isCompact_Icc
    (measurable_hopper _ _ _) (volume_subset_box hHZ ht)

private lemma weighted_balance (δ m : ℝ)
    (hH : 0 < H) (hHZ : H < Z0) (ht : 0 < Real.tan α)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α) (boundary Z0 H α μWall)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hWall : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hρ : IntegrableOn ρ (hopperDomain Z0 H α) volume)
    (hσ : ∀ i j, IntegrableOn (fun x => σ x i j) (hopperDomain Z0 H α) volume)
    (htn : ∀ i, Integrable (fun x => t_n x i) (boundary Z0 H α μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    (Z0 - H) ^ (-m) * (bottomForce (disk2 R1) H t_n -
        muHop α δ / R1 * bottomMoment (disk2 R1) H t_n) =
      Z0 ^ (-m) * topSurcharge (disk2 R0) t_n +
      (∫ x in hopperDomain Z0 H α, (Z0 - x 2) ^ (-m) * (ρ x * g)) +
      (∫ x, wallDiff Z0 α δ m t_n x ∂μWall) -
      (∫ x in hopperDomain Z0 H α, gradDiff Z0 α δ m σ x) := by
  intro R0 R1
  have hZ := hH.trans hHZ
  have hb := boundary_mem_box hH hHZ ht hWall
  let U := {x : Vec3 | x 2 < Z0}
  have hU : IsOpen U := isOpen_lt (continuous_apply 2) continuous_const
  have hcl : closure (hopperDomain Z0 H α) ⊆ U :=
    (closure_minimal (volume_subset_box hHZ ht) isClosed_Icc).trans (box_below_apex α hHZ)
  have hv : ContDiffOn ℝ 1 (vertical Z0 m) U := contDiffOn_hopper_eZ Z0 m
  have hr : ContDiffOn ℝ 1 (radial Z0 α δ m) U :=
    contDiffOn_hopper_horiz Z0 (muHop α δ / Real.tan α) m
  obtain ⟨hgv, hbv⟩ := integrable_tests hHZ ht hb hσ htn hv
  obtain ⟨hgr, hbr⟩ := integrable_tests hHZ ht hb hσ htn hr
  have hV := hGG U _ hU hcl hv (by rw [div_vertical]; exact integrable_weighted hHZ ht m g hρ)
    hgv hbv
  have hR := hGG U _ hU hcl hr (by rw [div_radial]; exact integrableOn_zero) hgr hbr
  -- Split each boundary integral before subtracting, preserving the outlet shear.
  have hcv := hbv.left_of_add_measure
  have hwv := hbv.right_of_add_measure
  have hcr := hbr.left_of_add_measure
  have hwr := hbr.right_of_add_measure
  have htv : Integrable (fun x => dotProduct (vertical Z0 m x) (t_n x))
      (siloBotMeasure (disk2 R0) 0) := hcv.left_of_add_measure
  have htr : Integrable (fun x => dotProduct (radial Z0 α δ m x) (t_n x))
      (siloBotMeasure (disk2 R0) 0) := hcr.left_of_add_measure
  have hQ : bottomForce (disk2 R0) 0 t_n = -topSurcharge (disk2 R0) t_n := by
    simp [bottomForce, topSurcharge, integral_neg]
  have hM : bottomMoment (disk2 R0) 0 t_n = 0 := by
    simpa only [bottomMoment, topMoment, integral_neg, neg_eq_zero, R0] using hM0
  have htop : siloTopMeasure (disk2 (hopperRadius Z0 α 0)) = siloBotMeasure (disk2 R0) 0 := rfl
  rw [div_vertical, integral_add_measure hcv hwv, htop,
    integral_add_measure htv hcv.right_of_add_measure, vertical_cap htv,
    vertical_cap hcv.right_of_add_measure, hQ, sub_zero] at hV
  rw [div_radial, integral_zero, zero_add, integral_add_measure hcr hwr, htop,
    integral_add_measure htr hcr.right_of_add_measure, radial_cap hZ ht htr,
    radial_cap hHZ ht hcr.right_of_add_measure, hM, mul_zero, zero_add] at hR
  unfold wallDiff gradDiff
  rw [integral_sub hwr hwv, integral_sub hgr hgv]
  linear_combination hR - hV

/-- Compare against a reference density using the exact integral of the power weight. -/
private lemma comparison (δ m ρref : ℝ)
    (hH : 0 < H) (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α) (boundary Z0 H α μWall)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hWall : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hρ : IntegrableOn ρ (hopperDomain Z0 H α) volume)
    (hσ : ∀ i j, IntegrableOn (fun x => σ x i j) (hopperDomain Z0 H α) volume)
    (htn : ∀ i, Integrable (fun x => t_n x i) (boundary Z0 H α μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    (bottomForce (disk2 R1) H t_n - muHop α δ / R1 * bottomMoment (disk2 R1) H t_n) -
      ((R1 / R0) ^ m * topSurcharge (disk2 R0) t_n +
       (ρref * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) =
    (Z0 - H) ^ m *
      ((∫ x in hopperDomain Z0 H α, (Z0 - x 2) ^ (-m) * (ρ x * g) -
         (Z0 - x 2) ^ (-m) * (ρref * g)) +
       (∫ x, wallDiff Z0 α δ m t_n x ∂μWall) -
       (∫ x in hopperDomain Z0 H α, gradDiff Z0 α δ m σ x)) := by
  intro R0 R1
  have hs := sub_pos.mpr hHZ
  have hZ := hH.trans hHZ
  have ht := tan_pos_of_mem_Ioo hα
  have href : IntegrableOn (fun _ => ρref) (hopperDomain Z0 H α) volume :=
    (continuousOn_const.integrableOn_compact
      (show IsCompact (box Z0 H α) from isCompact_Icc)).mono_set (volume_subset_box hHZ ht)
  rw [integral_sub (integrable_weighted hHZ ht m g hρ) (integrable_weighted hHZ ht m g href),
    integral_mul_const, integral_hopperDomain_rpow hH hHZ hα m]
  have hc : (Z0 - H) ^ m * (Z0 - H) ^ (-m) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  have hr : (Z0 - H) ^ m * Z0 ^ (-m) = (R1 / R0) ^ m := by
    have hu : R1 / R0 = (Z0 - H) / Z0 := by
      dsimp [R0, R1, hopperRadius]
      rw [sub_zero, mul_div_mul_right _ _ ht.ne']
    rw [hu, Real.div_rpow hs.le hZ.le, Real.rpow_neg hZ.le, div_eq_mul_inv]
  have hb := weighted_balance δ m hH hHZ ht hGG hWall hM0 hρ hσ htn
  have hscaled := congrArg (fun a : ℝ => (Z0 - H) ^ m * a) hb
  rw [← mul_assoc, hc, one_mul, mul_sub, mul_add, mul_add, ← mul_assoc, hr] at hscaled
  rw [hscaled]
  linear_combination (ρref * g * Real.pi * R1 ^ 3 / Real.tan α * Phi_m m (R1 / R0)) * hc

/-! ## Pointwise signs -/

private lemma cone_at_max {φloc φmax : ℝ} {S : Mat3}
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hloc : 0 < φloc ∧ φloc ≤ φmax ∧ InMohrCoulombZero φloc S) :
    InMohrCoulombZero φmax S := by
  obtain ⟨hpos, hle, hS⟩ := hloc
  have h0 : InMohrCoulomb φloc 0 S := by simpa [InMohrCoulomb] using hS
  have h := theorem_5C_heterogeneous_cone_inclusion (pc := 0)
    ⟨hpos, hle.trans_lt hφ.2⟩ hφ hle (by simp) h0
  simpa [InMohrCoulomb] using h

/-- Undivided wall identity at the extremal wall angle. Neither normal stress nor
radial traction occurs in a denominator. -/
private lemma wall_factor {μ σnn τw : ℝ} {x : Vec3}
    (m : ℝ) (hx : x 2 < Z0) (ht : 0 < Real.tan α)
    (hsum : 0 < α + Real.arctan μ ∧ α + Real.arctan μ < Real.pi / 2)
    (htr : dotProduct (horiz x) (horiz (t_n x)) =
      hopperRadius Z0 α (x 2) * (σnn * Real.cos α - τw * Real.sin α))
    (htz : t_n x 2 = σnn * Real.sin α + τw * Real.cos α) :
    ∃ c : ℝ, 0 < c ∧ wallDiff Z0 α (Real.arctan μ) m t_n x = c * (μ * σnn - τw) := by
  have hc := cos_pos_of_mem_Ioo hsum
  have hd := Real.cos_arctan_pos μ
  have hR : 0 < hopperRadius Z0 α (x 2) := mul_pos (sub_pos.mpr hx) ht
  have hsin : Real.sin (Real.arctan μ) = μ * Real.cos (Real.arctan μ) := by
    have htan := Real.tan_arctan μ
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hd.ne').mp htan
  refine ⟨(Z0 - x 2) ^ (-m) * Real.cos (Real.arctan μ) / Real.cos (α + Real.arctan μ),
    div_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx) _) hd) hc, ?_⟩
  unfold wallDiff
  rw [radial_dot hx ht, vertical_dot, htr, htz, mul_assoc, ← mul_assoc (_ / _),
    div_mul_cancel₀ _ hR.ne', ← mul_sub, hopper_wall_identity hc.ne', hsin]
  ring

/-- The magnitude of the shear entry is bounded by the shifted spectral threshold.
The remaining factor in the gradient difference is strictly positive. -/
private lemma grad_factor {x : Vec3} {K : ℝ} (σ : Vec3 → Mat3)
    (hx : x ∈ hopperDomain Z0 H α) (hHZ : H < Z0)
    (ht : 0 < Real.tan α) (hμ : 0 < muHop α δ) (hK : 0 < K)
    (hm : m = 2 * muHop α δ * K / Real.tan α) :
    |(m + 1) / (2 * (Z0 - x 2))| * vec2Norm (horiz x) ≤
        muHop α δ * K + (1 / 2 : ℝ) * Real.tan α ∧
    ∃ c : ℝ, 0 < c ∧ gradDiff Z0 α δ m σ x = c *
      (σ x 0 0 + σ x 1 1 + 2 * ((m + 1) / (2 * (Z0 - x 2))) *
        dotProduct (horiz x) (horizShear (σ x)) - 2 * K * σ x 2 2) := by
  have hxZ := hx.2.1.trans hHZ
  have hs := sub_pos.mpr hxZ
  constructor
  · have hr : vec2Norm (horiz x) ≤ hopperRadius Z0 α (x 2) :=
      (Real.sqrt_le_sqrt hx.2.2.le).trans_eq (Real.sqrt_sq (mul_pos hs ht).le)
    have hpos : 0 < m := by rw [hm]; positivity
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (m + 1) / (2 * (Z0 - x 2)) * ((Z0 - x 2) * Real.tan α) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by rw [hm]; field_simp [hs.ne', ht.ne']
  · refine ⟨muHop α δ / Real.tan α * (Z0 - x 2) ^ (-(m + 1)),
      mul_pos (div_pos hμ ht) (Real.rpow_pos_of_pos hs _), ?_⟩
    unfold gradDiff radial vertical
    rw [frobInner_gradVec_hopper_horiz hxZ, frobInner_gradVec_hopper_eZ hxZ, hm]
    field_simp [hs.ne', ht.ne', hμ.ne']

end VariableHopper

open VariableHopper

/-! ## Heterogeneous hopper bounds

The density and friction bounds can be one-sided. Only the density, stress
components and boundary traction components require integrability. The local
angle and wall coefficient enter through the almost-everywhere material and wall laws.
The radial and vertical projections of the wall stress are supplied explicitly.
-/

/-- **Theorem 5C(i), hopper lower bound (3A).** Test at the maximum wall
coefficient and maximum internal angle, and compare the body force with the
minimum density. The local wall law bounds the meridional shear in absolute value. -/
theorem theorem_5C_hopper_lower
    {Z0 H g α ρmin φmax μmax : ℝ} {ρ φ μw : Vec3 → ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 < H) (hHZ : H < Z0) (hg : 0 < g)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hμ : 0 ≤ μmax) (hs : α + Real.arctan μmax < Real.pi / 2)
    (hμh : muHop α (Real.arctan μmax) < 1 / Real.tan φmax)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), ρmin ≤ ρ x)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hμw : ∀ᵐ x ∂μWall, μw x ≤ μmax)
    (hWall : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧
      vec2Norm (horiz x) = hopperRadius Z0 α (x 2) ∧
      ∃ σnn τw : ℝ, 0 ≤ σnn ∧
        dotProduct (horiz x) (horiz (t_n x)) =
          hopperRadius Z0 α (x 2) * (σnn * Real.cos α - τw * Real.sin α) ∧
        t_n x 2 = σnn * Real.sin α + τw * Real.cos α ∧
        |τw| ≤ μw x * σnn)
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hIntρ : IntegrableOn ρ (hopperDomain Z0 H α) volume)
    (hIntσ : ∀ i j, IntegrableOn (fun x => σ x i j) (hopperDomain Z0 H α) volume)
    (hIntt : ∀ i, Integrable (fun x => t_n x i)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let δ := Real.arctan μmax
    let m := mHopPlus φmax α δ
    bottomForce (disk2 R1) H t_n - (muHop α δ / R1) * bottomMoment (disk2 R1) H t_n ≥
      (R1 / R0) ^ m * topSurcharge (disk2 R0) t_n +
      (ρmin * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0) := by
  intro R0 R1 δ m
  have hsum : 0 < α + δ ∧ α + δ < Real.pi / 2 :=
    ⟨add_pos_of_pos_of_nonneg hα.1 (Real.arctan_nonneg.mpr hμ), hs⟩
  have ht := tan_pos_of_mem_Ioo hα
  have hhop : 0 < muHop α δ := tan_pos_of_mem_Ioo hsum
  have hgeom := hWall.mono fun _ hx => And.intro hx.1 hx.2.1
  apply sub_nonneg.mp
  rw [comparison δ m ρmin hH hHZ hα hGG hgeom hM0 hIntρ hIntσ hIntt]
  refine mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hHZ) m).le
    (sub_nonneg.mpr (le_trans ?_ (add_nonneg ?_ ?_)))
  · obtain ⟨hK, _, hA⟩ := K_hop_plus_spec hφ hα hsum hμh
    have hKpos : 0 < K_hop_plus φmax α δ :=
      lt_trans (by have := sin_pos_of_mem_Ioo hφ; positivity) hK
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (measurable_hopper Z0 H α), hMC] with x hx hS
    obtain ⟨hξ, c, hc, he⟩ := grad_factor (m := m) σ hx hHZ ht hhop hKpos rfl
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (horiz_virial_le_zero hφ hA (cone_at_max hφ hS) hξ)
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurable_hopper Z0 H α), hρ] with x hx hρx
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρx hg.le)
      (Real.rpow_pos_of_pos (sub_pos.mpr (hx.2.1.trans hHZ)) _).le)
  · apply integral_nonneg_of_ae
    filter_upwards [hWall, hμw] with x ⟨hz, _, σnn, τw, hn, htr, htz, hτ⟩ hμx
    obtain ⟨c, hc, he⟩ := wall_factor m (hz.2.trans_lt hHZ) ht hsum htr htz
    rw [he]
    exact mul_nonneg hc.le (sub_nonneg.mpr
      (((le_abs_self τw).trans hτ).trans (mul_le_mul_of_nonneg_right hμx hn)))

/-- **Theorem 5C(iii), mobilized-slip hopper upper bound (3B).** The effective
wall angle is computed from the minimum coefficient, which can be zero. Only
that angle is constrained by the sum with the hopper half-angle. The wall law
uses the actual local coefficient, including at points of zero normal stress. -/
theorem theorem_5C_hopper_upper
    {Z0 H g α ρmax φmax μmin : ℝ} {ρ φ μw : Vec3 → ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 < H) (hHZ : H < Z0) (hg : 0 < g)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hμ : 0 ≤ μmin) (hs : α + Real.arctan μmin < Real.pi / 2)
    (hsec : 1 / Real.cos α < 2 / Real.sin φmax - 1)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hρ : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), ρ x ≤ ρmax)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hμw : ∀ᵐ x ∂μWall, μmin ≤ μw x)
    (hWall : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧
      vec2Norm (horiz x) = hopperRadius Z0 α (x 2) ∧
      ∃ σnn τw : ℝ, 0 ≤ σnn ∧
        dotProduct (horiz x) (horiz (t_n x)) =
          hopperRadius Z0 α (x 2) * (σnn * Real.cos α - τw * Real.sin α) ∧
        t_n x 2 = σnn * Real.sin α + τw * Real.cos α ∧
        τw = μw x * σnn)
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hIntρ : IntegrableOn ρ (hopperDomain Z0 H α) volume)
    (hIntσ : ∀ i j, IntegrableOn (fun x => σ x i j) (hopperDomain Z0 H α) volume)
    (hIntt : ∀ i, Integrable (fun x => t_n x i)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let δ := Real.arctan μmin
    let m := mHopMinus φmax α δ
    bottomForce (disk2 R1) H t_n - (muHop α δ / R1) * bottomMoment (disk2 R1) H t_n ≤
      (R1 / R0) ^ m * topSurcharge (disk2 R0) t_n +
      (ρmax * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0) := by
  intro R0 R1 δ m
  have hsum : 0 < α + δ ∧ α + δ < Real.pi / 2 :=
    ⟨add_pos_of_pos_of_nonneg hα.1 (Real.arctan_nonneg.mpr hμ), hs⟩
  have ht := tan_pos_of_mem_Ioo hα
  have hhop : 0 < muHop α δ := tan_pos_of_mem_Ioo hsum
  have hgeom := hWall.mono fun _ hx => And.intro hx.1 hx.2.1
  apply sub_nonpos.mp
  rw [comparison δ m ρmax hH hHZ hα hGG hgeom hM0 hIntρ hIntσ hIntt]
  refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (sub_pos.mpr hHZ) m).le
    (sub_nonpos.mpr (le_trans (b := 0) (add_nonpos ?_ ?_) ?_))
  · apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (measurable_hopper Z0 H α), hρ] with x hx hρx
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρx hg.le)
      (Real.rpow_pos_of_pos (sub_pos.mpr (hx.2.1.trans hHZ)) _).le)
  · apply integral_nonpos_of_ae
    filter_upwards [hWall, hμw] with x ⟨hz, _, σnn, τw, hn, htr, htz, hτ⟩ hμx
    obtain ⟨c, hc, he⟩ := wall_factor m (hz.2.trans_lt hHZ) ht hsum htr htz
    rw [he, hτ]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hμx hn))
  · obtain ⟨hK, _, _, hA⟩ := K_hop_minus_spec hφ hα hsum hsec
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurable_hopper Z0 H α), hMC] with x hx hS
    obtain ⟨hξ, c, hc, he⟩ := grad_factor (m := m) σ hx hHZ ht hhop hK rfl
    rw [he]
    exact mul_nonneg hc.le (horiz_virial_ge_zero hφ hA (cone_at_max hφ hS) hξ)

end GranularArching
