-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Hopper

/-!
# The conical wall frame and the outlet solid in Theorem 3

The power-law bounds use the same traction trace as the weak balance. The radius
equation and the position of the virtual apex ensure that the wall is off the axis.

* `theorem_3_1_hopper_lower_coulomb` uses the full tangential traction norm.
* `theorem_3_2_hopper_upper_mobilized` uses the downward slip equality.
* `theorem_3_3_hopper_outlet_floor` uses containment of the outlet solid to
  discharge integrability of the body force.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-! ## The orthonormal wall frame of Section 5, Step 1 -/

/-- Horizontal radial direction at a point off the axis. -/
def hopperRadial (x : Vec3) : Vec2 :=
  (vec2Norm (horiz x))⁻¹ • horiz x

/-- Outward unit normal on the converging wall, with positive vertical component. -/
def hopperWallNormal (α : ℝ) (x : Vec3) : Vec3 :=
  Real.cos α • horizVec3 (hopperRadial x) + Real.sin α • eZ

/-- Downward unit tangent along a generator of the cone. -/
def hopperWallTangent (α : ℝ) (x : Vec3) : Vec3 :=
  (-Real.sin α) • horizVec3 (hopperRadial x) + Real.cos α • eZ

/-- Azimuthal unit tangent to the horizontal circle. -/
def hopperWallAzimuth (x : Vec3) : Vec3 :=
  horizVec3 (horizTangent (hopperRadial x))

lemma hopperRadial_unit {x : Vec3} (hx : 0 < vec2Norm (horiz x)) :
    vec2NormSq (hopperRadial x) = 1 := by
  have hsq : vec2Norm (horiz x) ^ 2 = dotProduct (horiz x) (horiz x) :=
    Real.sq_sqrt (vec2NormSq_nonneg _)
  unfold hopperRadial vec2NormSq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
  field_simp

theorem hopper_wall_frame (α : ℝ) {x : Vec3} (hx : 0 < vec2Norm (horiz x)) :
    IsOrthonormalFrame3 (hopperWallNormal α x) (hopperWallTangent α x)
      (hopperWallAzimuth x) := by
  have hu := hopperRadial_unit hx
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two] at hu
  have hsc := Real.sin_sq_add_cos_sq α
  unfold IsOrthonormalFrame3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hopperWallNormal, hopperWallTangent, hopperWallAzimuth, horizTangent, horizVec3,
      eZ, vec3NormSq, dotProduct, Fin.sum_univ_three]
  · linear_combination Real.cos α ^ 2 * hu + hsc
  · linear_combination Real.sin α ^ 2 * hu + hsc
  · linear_combination hu
  · linear_combination -(Real.sin α * Real.cos α) * hu
  · ring
  · ring

/-- Invert the meridional rotation for any traction vector. -/
theorem hopper_wall_projections (α : ℝ) (x v : Vec3) :
    let σnn := dotProduct (hopperWallNormal α x) v
    let τw := dotProduct (hopperWallTangent α x) v
    dotProduct (hopperRadial x) (horiz v) = σnn * Real.cos α - τw * Real.sin α ∧
    v 2 = σnn * Real.sin α + τw * Real.cos α := by
  have hr : dotProduct (horizVec3 (hopperRadial x)) v =
      dotProduct (hopperRadial x) (horiz v) := by
    simp [horizVec3, horiz, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have hz : dotProduct eZ v = v 2 := by simp [eZ, dotProduct, Fin.sum_univ_three]
  simp only [hopperWallNormal, hopperWallTangent, add_dotProduct, smul_dotProduct,
    smul_eq_mul, hr, hz]
  constructor
  · linear_combination -(dotProduct (hopperRadial x) (horiz v)) * Real.sin_sq_add_cos_sq α
  · linear_combination -(v 2) * Real.sin_sq_add_cos_sq α

/-- Full traction decomposition, allowing nonzero circumferential shear. -/
theorem hopper_wall_decomposition (α : ℝ) {x : Vec3} (hx : 0 < vec2Norm (horiz x)) (v : Vec3) :
    v = dotProduct (hopperWallNormal α x) v • hopperWallNormal α x +
        dotProduct (hopperWallTangent α x) v • hopperWallTangent α x +
        dotProduct (hopperWallAzimuth x) v • hopperWallAzimuth x := by
  have hu := hopperRadial_unit hx
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two] at hu
  have hcyl : v = dotProduct (hopperRadial x) (horiz v) • horizVec3 (hopperRadial x) +
      v 2 • eZ + dotProduct (hopperWallAzimuth x) v • hopperWallAzimuth x := by
    ext i
    fin_cases i <;>
      simp [hopperWallAzimuth, horizTangent, horizVec3, horiz, eZ, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
    · linear_combination -(v 0) * hu
    · linear_combination -(v 1) * hu
  refine hcyl.trans ?_
  obtain ⟨hr, hz⟩ := hopper_wall_projections α x v
  rw [hr, hz]
  ext i
  simp only [hopperWallNormal, hopperWallTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Euclidean norm of the tangential traction is the norm of both tangent projections. -/
theorem hopper_wall_shear_norm (α : ℝ) {x : Vec3} (hx : 0 < vec2Norm (horiz x)) (v : Vec3) :
    vec3Norm (v - dotProduct (hopperWallNormal α x) v • hopperWallNormal α x) =
      Real.sqrt (dotProduct (hopperWallTangent α x) v ^ 2 +
        dotProduct (hopperWallAzimuth x) v ^ 2) := by
  obtain ⟨_, ht, ha, _, _, hta⟩ := hopper_wall_frame α hx
  have hshear : v - dotProduct (hopperWallNormal α x) v • hopperWallNormal α x =
      dotProduct (hopperWallTangent α x) v • hopperWallTangent α x +
      dotProduct (hopperWallAzimuth x) v • hopperWallAzimuth x := by
    rw [sub_eq_iff_eq_add, add_comm, ← add_assoc]
    exact hopper_wall_decomposition α hx v
  rw [hshear]
  unfold vec3Norm vec3NormSq
  unfold vec3NormSq at ht ha
  congr 1
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (hopperWallAzimuth x) (hopperWallTangent α x), ht, ha, hta]
  ring

/-! ## From the three-dimensional wall law to the meridional inequality -/

/-- Coulomb friction without adhesion on the cone, applied to a traction vector. -/
def HopperWallCoulomb (α δw : ℝ) (x v : Vec3) : Prop :=
  let n := hopperWallNormal α x
  let σnn := dotProduct n v
  0 ≤ σnn ∧ vec3Norm (v - σnn • n) ≤ Real.tan δw * σnn

/-- The same law in the two wall-tangent components of Section 2. -/
theorem hopperWallCoulomb_iff (α δw : ℝ) {x : Vec3} (hx : 0 < vec2Norm (horiz x)) (v : Vec3) :
    HopperWallCoulomb α δw x v ↔
      0 ≤ dotProduct (hopperWallNormal α x) v ∧
      Real.sqrt (dotProduct (hopperWallTangent α x) v ^ 2 +
        dotProduct (hopperWallAzimuth x) v ^ 2) ≤
        Real.tan δw * dotProduct (hopperWallNormal α x) v := by
  simp only [HopperWallCoulomb, hopper_wall_shear_norm α hx v]

lemma hopper_wall_cos_pos {α δw : ℝ} (hα : 0 < α) (hδ : 0 ≤ δw)
    (hsum : α + δw < Real.pi / 2) : 0 < Real.cos δw :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- A one-sided consequence of full Coulomb friction, including zero compression. -/
theorem hopper_wall_friction {α δw : ℝ} {x v : Vec3} (hx : 0 < vec2Norm (horiz x))
    (hcos : 0 < Real.cos δw) (hc : HopperWallCoulomb α δw x v) :
    dotProduct (hopperWallTangent α x) v * Real.cos δw ≤
      dotProduct (hopperWallNormal α x) v * Real.sin δw := by
  have hcone := ((hopperWallCoulomb_iff α δw hx v).mp hc).2
  set τw := dotProduct (hopperWallTangent α x) v
  set σnn := dotProduct (hopperWallNormal α x) v
  have hle : τw ≤ Real.tan δw * σnn := by
    refine le_trans (le_abs_self _) (le_trans ?_ hcone)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  calc
    τw * Real.cos δw ≤ Real.tan δw * σnn * Real.cos δw :=
      mul_le_mul_of_nonneg_right hle hcos.le
    _ = σnn * Real.sin δw := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp

/-- Step 1 for the actual radial and vertical components of the trace. The undivided
identity avoids any assumption that either the compression or the radial traction is positive. -/
theorem hopper_wall_traction_identity {α δw : ℝ} (hcos : Real.cos (α + δw) ≠ 0) (x v : Vec3) :
    let σnn := dotProduct (hopperWallNormal α x) v
    let τw := dotProduct (hopperWallTangent α x) v
    muHop α δw * dotProduct (hopperRadial x) (horiz v) - v 2 =
      (σnn * Real.sin δw - τw * Real.cos δw) / Real.cos (α + δw) := by
  obtain ⟨htr, htz⟩ := hopper_wall_projections α x v
  rw [htr, htz]
  exact hopper_wall_identity hcos

/-- The wall inequality is sharp exactly at mobilized downward slip. -/
theorem hopper_wall_traction_bound {α δw : ℝ} {x v : Vec3}
    (hα : 0 < α) (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hx : 0 < vec2Norm (horiz x)) (hc : HopperWallCoulomb α δw x v) :
    v 2 ≤ muHop α δw * dotProduct (hopperRadial x) (horiz v) ∧
    (v 2 = muHop α δw * dotProduct (hopperRadial x) (horiz v) ↔
      dotProduct (hopperWallTangent α x) v =
        Real.tan δw * dotProduct (hopperWallNormal α x) v) := by
  have hd := hopper_wall_cos_pos hα hδ hsum
  have hs := cos_pos_of_mem_Ioo ⟨add_pos_of_pos_of_nonneg hα hδ, hsum⟩
  have hid := hopper_wall_traction_identity hs.ne' x v
  constructor
  · apply sub_nonneg.mp
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr (hopper_wall_friction hx hd hc)) hs.le
  · rw [eq_comm, ← sub_eq_zero, hid, div_eq_zero_iff, or_iff_left hs.ne',
      sub_eq_zero, eq_comm, ← eq_div_iff hd.ne', Real.tan_eq_sin_div_cos,
      div_mul_eq_mul_div, mul_comm (Real.sin δw)]

/-- Under full Coulomb friction, mobilization leaves no azimuthal shear. -/
theorem hopper_wall_azimuth_eq_zero {α δw : ℝ} {x v : Vec3}
    (hx : 0 < vec2Norm (horiz x)) (hc : HopperWallCoulomb α δw x v)
    (hmob : dotProduct (hopperWallTangent α x) v =
      Real.tan δw * dotProduct (hopperWallNormal α x) v) :
    dotProduct (hopperWallAzimuth x) v = 0 := by
  have hcone := ((hopperWallCoulomb_iff α δw hx v).mp hc).2
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcone 2
  rw [Real.sq_sqrt (by positivity), hmob] at hsq
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hsq]) (sq_nonneg _))

/-- On the geometric wall, the radial term in the horizontal test includes the radius. -/
theorem hopper_wall_moment_projections {Z0 α : ℝ} {x : Vec3} (v : Vec3)
    (hx : 0 < vec2Norm (horiz x)) (hr : vec2Norm (horiz x) = hopperRadius Z0 α (x 2)) :
    let σnn := dotProduct (hopperWallNormal α x) v
    let τw := dotProduct (hopperWallTangent α x) v
    dotProduct (horiz x) (horiz v) =
        hopperRadius Z0 α (x 2) * (σnn * Real.cos α - τw * Real.sin α) ∧
      v 2 = σnn * Real.sin α + τw * Real.cos α := by
  obtain ⟨htr, htz⟩ := hopper_wall_projections α x v
  refine ⟨?_, htz⟩
  rw [← htr, ← hr, hopperRadial, smul_dotProduct, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hx.ne', one_mul]

/-! ## Power-law bounds with wall hypotheses on the traction trace -/

/-- Theorem 3(1) under the full, adhesion-free Coulomb law on the conical wall. -/
theorem theorem_3_1_hopper_lower_coulomb
    {Z0 H ρ g φ α δw : ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hμh : muHop α δw < 1 / Real.tan φ)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ x ∂μWall,
      x 2 < Z0 ∧
      vec2Norm (horiz x) = hopperRadius Z0 α (x 2) ∧
      HopperWallCoulomb α δw x (t_n x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hInt1_div : IntegrableOn
      (fun x => dotProduct ((Z0 - x 2) ^ (-mHopPlus φ α δw) • eZ) ((ρ * g) • eZ))
      (hopperDomain Z0 H α) volume)
    (hInt1_grad : IntegrableOn
      (fun x => frobInner (gradVec
        (fun y => (Z0 - y 2) ^ (-mHopPlus φ α δw) • eZ) x) (σ x))
      (hopperDomain Z0 H α) volume)
    (hInt1_bdy : Integrable
      (fun x => dotProduct ((Z0 - x 2) ^ (-mHopPlus φ α δw) • eZ) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall))
    (hInt2_div : IntegrableOn
      (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopPlus φ α δw + 1))) •
        horizVec3 (horiz x)) ((ρ * g) • eZ))
      (hopperDomain Z0 H α) volume)
    (hInt2_grad : IntegrableOn
      (fun x => frobInner (gradVec
        (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mHopPlus φ α δw + 1))) •
        horizVec3 (horiz y)) x) (σ x))
      (hopperDomain Z0 H α) volume)
    (hInt2_bdy : Integrable
      (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopPlus φ α δw + 1))) •
        horizVec3 (horiz x)) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let mp := mHopPlus φ α δw
    bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n ≥
      (R1 / R0) ^ mp * topSurcharge (disk2 R0) t_n +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mp (R1 / R0) := by
  have hs : 0 < α + δw ∧ α + δw < Real.pi / 2 := ⟨add_pos_of_pos_of_nonneg hα.1 hδ, hsum⟩
  have hcos := hopper_wall_cos_pos hα.1 hδ hsum
  refine theorem_3_1_hopper_lower hH hHZ hφ hα hs hμh hGG hMC ?_ hM0
    hInt1_div hInt1_grad hInt1_bdy hInt2_div hInt2_grad hInt2_bdy
  filter_upwards [hWall] with x ⟨hxZ, hr, hc⟩
  have hx : 0 < vec2Norm (horiz x) := by
    rw [hr]
    exact mul_pos (sub_pos.mpr hxZ) (tan_pos_of_mem_Ioo hα)
  obtain ⟨htr, htz⟩ := hopper_wall_moment_projections (t_n x) hx hr
  exact ⟨hxZ, hr, dotProduct (hopperWallNormal α x) (t_n x),
    dotProduct (hopperWallTangent α x) (t_n x), htr, htz, hopper_wall_friction hx hcos hc⟩

/-- Theorem 3(2) under mobilized downward slip. The downward projection equals
`tan δw` times the normal projection. This bound needs no further shear constraint. -/
theorem theorem_3_2_hopper_upper_mobilized
    {Z0 H ρ g φ α δw : ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1)
    (hGG : SatisfiesGaussGreen (hopperDomain Z0 H α)
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ x ∂μWall,
      x 2 < Z0 ∧
      vec2Norm (horiz x) = hopperRadius Z0 α (x 2) ∧
      dotProduct (hopperWallTangent α x) (t_n x) =
        Real.tan δw * dotProduct (hopperWallNormal α x) (t_n x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t_n = 0)
    (hInt1_div : IntegrableOn
      (fun x => dotProduct ((Z0 - x 2) ^ (-mHopMinus φ α δw) • eZ) ((ρ * g) • eZ))
      (hopperDomain Z0 H α) volume)
    (hInt1_grad : IntegrableOn
      (fun x => frobInner (gradVec
        (fun y => (Z0 - y 2) ^ (-mHopMinus φ α δw) • eZ) x) (σ x))
      (hopperDomain Z0 H α) volume)
    (hInt1_bdy : Integrable
      (fun x => dotProduct ((Z0 - x 2) ^ (-mHopMinus φ α δw) • eZ) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall))
    (hInt2_div : IntegrableOn
      (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopMinus φ α δw + 1))) •
        horizVec3 (horiz x)) ((ρ * g) • eZ))
      (hopperDomain Z0 H α) volume)
    (hInt2_grad : IntegrableOn
      (fun x => frobInner (gradVec
        (fun y => ((muHop α δw / Real.tan α) * (Z0 - y 2) ^ (-(mHopMinus φ α δw + 1))) •
        horizVec3 (horiz y)) x) (σ x))
      (hopperDomain Z0 H α) volume)
    (hInt2_bdy : Integrable
      (fun x => dotProduct (((muHop α δw / Real.tan α) * (Z0 - x 2) ^ (-(mHopMinus φ α δw + 1))) •
        horizVec3 (horiz x)) (t_n x))
      (siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
       siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall)) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let mm := mHopMinus φ α δw
    bottomForce (disk2 R1) H t_n - (muHop α δw / R1) * bottomMoment (disk2 R1) H t_n ≤
      (R1 / R0) ^ mm * topSurcharge (disk2 R0) t_n +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m mm (R1 / R0) := by
  have hs : 0 < α + δw ∧ α + δw < Real.pi / 2 := ⟨add_pos_of_pos_of_nonneg hα.1 hδ, hsum⟩
  have hcos := hopper_wall_cos_pos hα.1 hδ hsum
  refine theorem_3_2_hopper_upper hH hHZ hφ hα hs hcos.ne' hsec hGG hMC ?_ hM0
    hInt1_div hInt1_grad hInt1_bdy hInt2_div hInt2_grad hInt2_bdy
  filter_upwards [hWall] with x ⟨hxZ, hr, hmob⟩
  have hx : 0 < vec2Norm (horiz x) := by
    rw [hr]
    exact mul_pos (sub_pos.mpr hxZ) (tan_pos_of_mem_Ioo hα)
  obtain ⟨htr, htz⟩ := hopper_wall_moment_projections (t_n x) hx hr
  exact ⟨hxZ, hr, dotProduct (hopperWallNormal α x) (t_n x),
    dotProduct (hopperWallTangent α x) (t_n x), htr, htz, hmob⟩

/-! ## The inscribed outlet solid of Section 5, Step 6 -/

lemma hopperRadius_sq_antitone {Z0 z z' : ℝ} (α : ℝ) (hz : z ≤ z') (hz' : z' ≤ Z0) :
    hopperRadius Z0 α z' ^ 2 ≤ hopperRadius Z0 α z ^ 2 := by
  unfold hopperRadius
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hz') (sub_le_sub_left hz Z0) 2) (sq_nonneg _)

/-- The outlet solid lies inside the hopper even when its roof is truncated at the top.
The squared radii are monotone up to the apex, independently of the roof angle. -/
theorem eikonalSolid_outlet_subset_hopperDomain {Z0 H α φ : ℝ} (hHZ : H ≤ Z0) :
    eikonalSolid (disk2 (hopperRadius Z0 α H)) H φ ⊆ hopperDomain Z0 H α := by
  rintro x ⟨hp, hlo, hhi⟩
  have hz : 0 < x 2 := lt_of_le_of_lt (sub_nonneg.mpr (min_le_left _ _)) hlo
  have hr : vec2NormSq (horiz x) < hopperRadius Z0 α H ^ 2 := hp
  exact ⟨hz, hhi, hr.trans_le (hopperRadius_sq_antitone α hhi.le hHZ)⟩

private lemma hopperDomain_subset_box {Z0 H α : ℝ} (hHZ : H ≤ Z0) :
    let R := |hopperRadius Z0 α 0|
    hopperDomain Z0 H α ⊆ Icc ![-R, -R, 0] ![R, R, H] := by
  intro R x hx
  obtain ⟨hz, hH, hr⟩ := hx
  have hs := hr.trans_le (hopperRadius_sq_antitone α hz.le (hH.le.trans hHZ))
  simp [vec2NormSq, horiz, dotProduct, Fin.sum_univ_two] at hs
  have hx0 : |x 0| ≤ R := sq_le_sq.mp (by nlinarith [sq_nonneg (x 1)])
  have hx1 : |x 1| ≤ R := sq_le_sq.mp (by nlinarith [sq_nonneg (x 0)])
  constructor
  · intro i
    fin_cases i
    · exact (abs_le.mp hx0).1
    · exact (abs_le.mp hx1).1
    · exact hz.le
  · intro i
    fin_cases i
    · exact (abs_le.mp hx0).2
    · exact (abs_le.mp hx1).2
    · exact hH.le

/-- Theorem 3(3) at the actual outlet radius. The constant body-force term is
integrable by containment in the bounded hopper. The roof trace is on the interior solid. -/
theorem theorem_3_3_hopper_outlet_floor
    {Z0 H ρ g φ α c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2)
    (hρg : 0 < ρ * g) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : hopperRadius Z0 α H / Real.tan φ ≤ H)
    (hEik : HasEikonalRoofRepresentation (disk2 (hopperRadius Z0 α H)) H φ c
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x))
      (eikonalBoundaryMeasure (disk2 (hopperRadius Z0 α H)) H φ)) :
    let R1 := hopperRadius Z0 α H
    bottomForce (disk2 R1) H t_n ≥
      Real.pi * R1 ^ 2 / Real.tan φ * ((1 / 3 : ℝ) * ρ * g * R1 - c) ∧
    (bottomForce (disk2 R1) H t_n = 0 → R1 ≤ 3 * c / (ρ * g)) := by
  have hR : 0 < hopperRadius Z0 α H := mul_pos (sub_pos.mpr hHZ) (tan_pos_of_mem_Ioo hα)
  refine theorem_3_3_outlet_eikonal_floor hR hρg hφ hdeep hEik ?_ hInt_bdy
  have hsub := (eikonalSolid_outlet_subset_hopperDomain (α := α) (φ := φ) hHZ.le).trans
    (hopperDomain_subset_box hHZ.le)
  exact integrableOn_const (hs := ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne)

end GranularArching
