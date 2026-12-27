-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.HopperFrame
public import GranularArching.Theorems.Screening
public import GranularArching.Theorems.SiloTrace

/-!
# Theorem 3(1) and (2) on a rough outlet

The same weak traction enters the conical wall law, the two power-law tests
and the effective moment estimate on the outlet disk. The lower bound uses
both tangential projections in the Coulomb law. The upper bound needs only
the mobilized downward projection and a subcritical outlet.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

set_option autoImplicit false

namespace GranularArching

/-- Area on the two horizontal disks and the conical wall. -/
abbrev hopperBoundaryMeasure (Z0 H α : ℝ) (μWall : Measure Vec3) : Measure Vec3 :=
  siloTopMeasure (disk2 (hopperRadius Z0 α 0)) +
    siloBotMeasure (disk2 (hopperRadius Z0 α H)) H + μWall

variable {Z0 H α δw φ μb ρ g : ℝ} {μWall : Measure Vec3}
    {σ : Vec3 → Mat3} {b t : Vec3 → Vec3}

private lemma hopper_interior_depth (Z0 H α : ℝ) :
    ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), x 2 < H :=
  (ae_restrict_iff (isOpen_lt (continuous_apply 2) continuous_const).measurableSet).mpr
    (ae_of_all _ fun _ hx => hx.2.1)

private lemma hopper_boundary_depth (Z0 α : ℝ) (hH : 0 ≤ H)
    (hw : ∀ᵐ x ∂μWall, x 2 ≤ H) :
    ∀ᵐ x ∂hopperBoundaryMeasure Z0 H α μWall, x 2 ≤ H := by
  have hm : MeasurableSet {x : Vec3 | x 2 ≤ H} :=
    (isClosed_le (continuous_apply 2) continuous_const).measurableSet
  rw [hopperBoundaryMeasure, ae_add_measure_iff, ae_add_measure_iff,
    siloTopMeasure, siloBotMeasure, ae_map_iff (measurable_mkVec3_const 0).aemeasurable hm,
    ae_map_iff (measurable_mkVec3_const H).aemeasurable hm]
  exact ⟨⟨ae_of_all _ (fun _ => hH), ae_of_all _ (fun _ => le_rfl)⟩, hw⟩

/-- A smooth cutoff fixes every point with depth at most `H` and sends points
at depth `Z0` or greater to the origin. Precomposition preserves the test on
the boundary almost everywhere and its gradient throughout the interior. -/
theorem Body.hopper_tests
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall) σ b t)
    (hH : 0 < H) (hHZ : H < Z0) (hw : ∀ᵐ x ∂μWall, x 2 ≤ H)
    {v : Vec3 → Vec3} (hv : ContDiffOn ℝ 1 v {x | x 2 < Z0}) :
    IntegrableOn (fun x => dotProduct (v x) (b x)) (hopperDomain Z0 H α) volume ∧
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) (hopperDomain Z0 H α) volume ∧
    Integrable (fun x => dotProduct (v x) (t x)) (hopperBoundaryMeasure Z0 H α μWall) := by
  let p := fun x : Vec3 => Real.smoothTransition ((Z0 - x 2) / (Z0 - H)) • x
  have hp : ContDiff ℝ 1 p := by unfold p; fun_prop
  have hfix (x : Vec3) (hx : x 2 ≤ H) : p x = x := by
    have hle : 1 ≤ (Z0 - x 2) / (Z0 - H) :=
      (one_le_div (sub_pos.mpr hHZ)).mpr (sub_le_sub_left hx _)
    simp [p, Real.smoothTransition.one_of_one_le hle]
  have hmap (x : Vec3) : p x ∈ {y : Vec3 | y 2 < Z0} := by
    change p x 2 < Z0
    rcases le_or_gt (x 2) H with hx | hx
    · rw [hfix x hx]
      exact hx.trans_lt hHZ
    rcases lt_or_ge (x 2) Z0 with hz | hz
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (hH.trans hx).le
        (Real.smoothTransition.le_one _)) hz
    · have hle := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_pos.mpr hHZ).le
      simpa [p, Real.smoothTransition.zero_of_nonpos hle] using hH.trans hHZ
  obtain ⟨hb, hσ, ht⟩ := h.tests _ (hv.comp_contDiff hp hmap)
  refine ⟨Integrable.congr hb ?_, Integrable.congr hσ ?_, ht.congr ?_⟩
  · filter_upwards [hopper_interior_depth Z0 H α] with x hx
    simp only [Function.comp_apply, hfix x hx.le]
  · filter_upwards [hopper_interior_depth Z0 H α] with x hx
    have he : gradVec (v ∘ p) x = gradVec v x := by
      funext i j
      have heq : (fun y => (v ∘ p) y i) =ᶠ[𝓝 x] (fun y => v y i) := by
        have hlt : {y : Vec3 | y 2 < H} ∈ 𝓝 x :=
          (isOpen_lt (continuous_apply 2) continuous_const).mem_nhds hx
        filter_upwards [hlt] with y hy
        simp only [Function.comp_apply, hfix y (le_of_lt hy)]
      unfold gradVec
      rw [heq.fderiv_eq]
    rw [he]
  · filter_upwards [hopper_boundary_depth Z0 α hH.le hw] with x hx
    simp only [Function.comp_apply, hfix x hx]

/-- The weak horizontal trace caps outlet friction by the bulk friction.
The only wall support condition needed here is the depth bound `x 2 ≤ H`. -/
theorem hopper_moment
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall) σ b t)
    (hH : 0 ≤ H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hw : ∀ᵐ x ∂μWall, x 2 ≤ H)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict (disk2 (hopperRadius Z0 α H)),
      vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) :
    let R1 := hopperRadius Z0 α H
    |bottomMoment (disk2 R1) H t| ≤ min μb (Real.tan φ) * R1 * bottomForce (disk2 R1) H t := by
  have hR : 0 < hopperRadius Z0 α H := mul_pos (sub_pos.mpr hHZ) (tan_pos_of_mem_Ioo hα)
  refine effective_moment h hφ (Measure.le_add_right (Measure.le_add_left le_rfl))
    (hopper_interior_depth Z0 H α) (hopper_boundary_depth Z0 α hH hw) hMC hR.le ?_
    (disk2_measurableSet _) hb hfr
  intro p hp
  exact Real.sqrt_le_iff.mpr ⟨hR.le, le_of_lt hp⟩

/-- The angle restriction in 3(1) guarantees a positive subcritical denominator
for every outlet coefficient, since the bulk bounds the effective coefficient. -/
theorem hopper_subcritical_denominator_pos
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hα : 0 < α) (hδ : 0 ≤ δw)
    (hsum : α + δw < Real.pi / 2) (hμh : muHop α δw < 1 / Real.tan φ) (μb : ℝ) :
    0 < 1 - muHop α δw * min μb (Real.tan φ) := by
  have hh : 0 < muHop α δw := tan_pos_of_mem_Ioo ⟨add_pos_of_pos_of_nonneg hα hδ, hsum⟩
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (min_le_right _ _) hh.le).trans_lt
    ((lt_div_iff₀ (tan_pos_of_mem_Ioo hφ)).mp hμh))

/-- The negative moment can raise the corrected force above the outlet force.
This is the opposite side of `hopper_weighted_force_le`. -/
lemma hopper_corrected_force_le {R1 F M μh : ℝ}
    (hR1 : 0 < R1) (hμh : 0 ≤ μh) (hM : |M| ≤ μb * R1 * F) :
    F - (μh / R1) * M ≤ (1 + μh * μb) * F := by
  calc
    F - (μh / R1) * M = F + (μh / R1) * (-M) := by rw [mul_neg, sub_eq_add_neg]
    _ ≤ F + (μh / R1) * (μb * R1 * F) := add_le_add_right
      (mul_le_mul_of_nonneg_left ((neg_le_abs M).trans hM) (div_nonneg hμh hR1.le)) _
    _ = (1 + μh * μb) * F := by field_simp

/-- Theorem 3(1) with the outlet moment eliminated. The conical wall can
carry azimuthal shear. No extra restriction on outlet friction is needed. -/
theorem theorem_3_1_hopper_rough_lower
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall)
      σ (fun _ => (ρ * g) • eZ) t)
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hμh : muHop α δw < 1 / Real.tan φ)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ x ∂μWall, x 2 ≤ H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hCoulomb : ∀ᵐ x ∂μWall,
      0 ≤ dotProduct (hopperWallNormal α x) (t x) ∧
      Real.sqrt (dotProduct (hopperWallTangent α x) (t x) ^ 2 +
        dotProduct (hopperWallAzimuth x) (t x) ^ 2) ≤
        Real.tan δw * dotProduct (hopperWallNormal α x) (t x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t = 0)
    (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict (disk2 (hopperRadius Z0 α H)),
      vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let m := mHopPlus φ α δw
    (1 + muHop α δw * min μb (Real.tan φ))⁻¹ *
        ((R1 / R0) ^ m * topSurcharge (disk2 R0) t +
          (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) ≤
      bottomForce (disk2 R1) H t := by
  intro R0 R1 m
  have hw : ∀ᵐ x ∂μWall, x 2 ≤ H := hWall.mono fun _ hx => hx.1
  have hV := h.hopper_tests hH hHZ hw (contDiffOn_hopper_eZ Z0 m)
  have hR := h.hopper_tests hH hHZ hw
    (contDiffOn_hopper_horiz Z0 (muHop α δw / Real.tan α) m)
  have hR1 : 0 < R1 := mul_pos (sub_pos.mpr hHZ) (tan_pos_of_mem_Ioo hα)
  have hh : 0 < muHop α δw := tan_pos_of_mem_Ioo ⟨add_pos_of_pos_of_nonneg hα.1 hδ, hsum⟩
  have hden : 0 < 1 + muHop α δw * min μb (Real.tan φ) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hh.le (le_min hb (tan_pos_of_mem_Ioo hφ).le))
  have hM := hopper_moment h hH.le hHZ hφ hα hw hMC hb hfr
  refine (inv_mul_le_iff₀ hden).mpr (le_trans ?_ (hopper_corrected_force_le hR1 hh.le hM))
  refine theorem_3_1_hopper_lower_coulomb hH hHZ hφ hα hδ hsum hμh h.gg hMC ?_ hM0
    hV.1 hV.2.1 hV.2.2 hR.1 hR.2.1 hR.2.2
  filter_upwards [hWall, hCoulomb] with x hx hc
  have hz := hx.1.trans_lt hHZ
  have hr : 0 < vec2Norm (horiz x) := by
    rw [hx.2]
    exact mul_pos (sub_pos.mpr hz) (tan_pos_of_mem_Ioo hα)
  exact ⟨hz, hx.2, (hopperWallCoulomb_iff α δw hr (t x)).mpr hc⟩

/-- Theorem 3(2) with the outlet moment eliminated. Only the downward
projection is prescribed on the wall. Subcriticality concerns the smaller
of the outlet and bulk friction coefficients. -/
theorem theorem_3_2_hopper_rough_upper
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall)
      σ (fun _ => (ρ * g) • eZ) t)
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φ (σ x))
    (hWall : ∀ᵐ x ∂μWall, x 2 ≤ H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hmob : ∀ᵐ x ∂μWall, dotProduct (hopperWallTangent α x) (t x) =
      Real.tan δw * dotProduct (hopperWallNormal α x) (t x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t = 0)
    (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict (disk2 (hopperRadius Z0 α H)),
      vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2)
    (hsub : muHop α δw * min μb (Real.tan φ) < 1) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let m := mHopMinus φ α δw
    bottomForce (disk2 R1) H t ≤
      (1 - muHop α δw * min μb (Real.tan φ))⁻¹ *
        ((R1 / R0) ^ m * topSurcharge (disk2 R0) t +
          (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) := by
  intro R0 R1 m
  have hw : ∀ᵐ x ∂μWall, x 2 ≤ H := hWall.mono fun _ hx => hx.1
  have hV := h.hopper_tests hH hHZ hw (contDiffOn_hopper_eZ Z0 m)
  have hR := h.hopper_tests hH hHZ hw
    (contDiffOn_hopper_horiz Z0 (muHop α δw / Real.tan α) m)
  have hR1 : 0 < R1 := mul_pos (sub_pos.mpr hHZ) (tan_pos_of_mem_Ioo hα)
  have hh : 0 < muHop α δw := tan_pos_of_mem_Ioo ⟨add_pos_of_pos_of_nonneg hα.1 hδ, hsum⟩
  have hM := hopper_moment h hH.le hHZ hφ hα hw hMC hb hfr
  refine theorem_3_2_subcritical_hopper_upper hR1 hh.le hsub hM ?_
  refine theorem_3_2_hopper_upper_mobilized hH hHZ hφ hα hδ hsum hsec h.gg hMC ?_ hM0
    hV.1 hV.2.1 hV.2.2 hR.1 hR.2.1 hR.2.2
  filter_upwards [hWall, hmob] with x hx hm using ⟨hx.1.trans_lt hHZ, hx.2, hm⟩

end GranularArching
