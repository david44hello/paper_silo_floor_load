-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.VariableHopper
public import GranularArching.Theorems.HopperFrame
public import GranularArching.Theorems.Body
public import GranularArching.Theorems.Outlet
public import GranularArching.Theorems.LocalCharts

/-!
# Heterogeneous hopper bounds on the weak traction

The conical wall is a level set of the difference of squared radii. Its normal
agrees with the wall frame, so the bulk yield criterion gives compression on
the wall. Theorem 5C(i) uses the local Coulomb bound on tangential traction.
Theorem 5C(iii) needs just the local downward slip equality.
Each bound retains the outlet moment first, then eliminates it by the
effective friction estimate on the outlet disk.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

set_option autoImplicit false

namespace GranularArching

variable {Z0 H α g φmax : ℝ} {μWall : Measure Vec3}
    {ρ φ μw : Vec3 → ℝ} {σ : Vec3 → Mat3} {b t : Vec3 → Vec3}

private lemma hopper_wall_radius_pos {x : Vec3} (hHZ : H < Z0)
    (hα : 0 < α ∧ α < Real.pi / 2) (hz : x 2 ≤ H)
    (hr : vec2Norm (horiz x) = hopperRadius Z0 α (x 2)) :
    0 < vec2Norm (horiz x) :=
  hr.symm ▸ mul_pos (sub_pos.mpr (hz.trans_lt hHZ)) (tan_pos_of_mem_Ioo hα)

private def coneLevel (Z0 α : ℝ) (x : Vec3) : ℝ :=
  vec2NormSq (horiz x) - hopperRadius Z0 α (x 2) ^ 2

private lemma coneLevel_smooth (Z0 α : ℝ) : ContDiff ℝ 2 (coneLevel Z0 α) := by
  unfold coneLevel
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two, horiz, hopperRadius,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

private lemma coneLevel_grad (Z0 α : ℝ) (x : Vec3) :
    levelGrad (coneLevel Z0 α) x =
      ![2 * x 0, 2 * x 1, 2 * hopperRadius Z0 α (x 2) * Real.tan α] := by
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have hR := ((hasFDerivAt_const Z0 x).sub (hasFDerivAt_coord 2 x)).mul_const (Real.tan α)
  have hd := ((h0.mul h0).add (h1.mul h1)).sub (hR.mul hR)
  have he : coneLevel Z0 α = fun y : Vec3 =>
      y 0 * y 0 + y 1 * y 1 - ((Z0 - y 2) * Real.tan α) * ((Z0 - y 2) * Real.tan α) := by
    funext y
    simp [coneLevel, vec2NormSq, dotProduct, Fin.sum_univ_two, horiz, hopperRadius, sq]
  ext j
  rw [levelGrad, he]
  erw [hd.fderiv]
  fin_cases j <;> simp [hopperRadius] <;> ring

private lemma coneLevel_wall {x : Vec3}
    (hα : 0 < α ∧ α < Real.pi / 2) (hx : 0 < vec2Norm (horiz x))
    (hr : vec2Norm (horiz x) = hopperRadius Z0 α (x 2)) :
    coneLevel Z0 α x = 0 ∧ levelGrad (coneLevel Z0 α) x ≠ 0 ∧
      levelNormal (coneLevel Z0 α) x = hopperWallNormal α x := by
  have hc := cos_pos_of_mem_Ioo hα
  let a := 2 * vec2Norm (horiz x) / Real.cos α
  have ha : 0 < a := div_pos (by positivity) hc
  have hg : levelGrad (coneLevel Z0 α) x = a • hopperWallNormal α x := by
    rw [coneLevel_grad, ← hr, Real.tan_eq_sin_div_cos]
    unfold horiz at hx
    ext j
    fin_cases j <;>
      simp [a, hopperWallNormal, hopperRadial, horizVec3, eZ, horiz] <;>
      field_simp
  have hn : vec3Norm (levelGrad (coneLevel Z0 α) x) = a := by
    have hu := (hopper_wall_frame α hx).1
    unfold vec3NormSq at hu
    rw [hg, vec3Norm, vec3NormSq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hu, mul_one, ← sq, Real.sqrt_sq ha.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [coneLevel, ← hr, vec2Norm, Real.sq_sqrt (vec2NormSq_nonneg _), sub_self]
  · intro he
    rw [he] at hn
    exact ha.ne (by simpa [vec3Norm, vec3NormSq] using hn)
  · rw [levelNormal, hn, hg, inv_smul_smul₀ ha.ne']

/-- Weak transmission of the bulk friction cone to the conical wall. Both
horizontal disks lie on the nonpositive side of the same level function. -/
theorem hopper_wall_trace
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall) σ b t)
    (hHZ : H < Z0) (hα : 0 < α ∧ α < Real.pi / 2)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φmax (σ x))
    (hw : ∀ᵐ x ∂μWall, x 2 ≤ H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2)) :
    ∀ᵐ x ∂μWall, ConeTrace φmax (hopperWallNormal α x) (t x) := by
  let _ := h.finite
  have hs := coneLevel_smooth Z0 α
  have hi : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), coneLevel Z0 α x < 0 :=
    (ae_restrict_iff (isOpen_lt hs.continuous continuous_const).measurableSet).mpr
      (ae_of_all _ fun _ hx => sub_neg.mpr hx.2.2)
  have hcap (z : ℝ) : ∀ᵐ x ∂siloBotMeasure (disk2 (hopperRadius Z0 α z)) z,
      coneLevel Z0 α x ≤ 0 := by
    refine (ae_map_iff (measurable_mkVec3_const z).aemeasurable
      (isClosed_le hs.continuous continuous_const).measurableSet).mpr ?_
    filter_upwards [ae_restrict_mem (disk2_measurableSet _)] with p hp
    have he : horiz (mkVec3 p z) = p := by ext i; fin_cases i <;> rfl
    rw [coneLevel, he]
    exact sub_nonpos.mpr (le_of_lt hp)
  have hwall := hw.mono fun _ hx => coneLevel_wall hα
    (hopper_wall_radius_pos hHZ hα hx.1 hx.2) hx.2
  have ho : ∀ᵐ x ∂hopperBoundaryMeasure Z0 H α μWall, coneLevel Z0 α x ≤ 0 :=
    ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨hcap 0, hcap H⟩,
      hwall.mono fun _ hx => hx.1.le⟩
  refine trace_on_local_patches (Measure.le_add_left le_rfl) ?_ hφ h.gg h.tests hMC
  filter_upwards [hwall] with x hx
  exact ⟨univ, univ_mem, coneLevel Z0 α, hs.contDiffAt, hx.2.1,
    hi.mono fun _ hy _ => hy, ho.mono fun _ hy _ => hy,
    hwall.mono fun _ hy _ => ⟨hy.1, hy.2.2⟩⟩

private lemma hopper_density_integrable
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall)
      σ (fun x => (ρ x * g) • eZ) t) (hg : 0 < g) :
    IntegrableOn ρ (hopperDomain Z0 H α) volume := by
  simpa [IntegrableOn, eZ, mul_assoc, hg.ne'] using (h.force 2).mul_const g⁻¹

private lemma hopper_bulk_at_max
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x)) :
    ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), InMohrCoulombZero φmax (σ x) := by
  filter_upwards [hMC] with x ⟨hp, hle, hS⟩
  have hloc : InMohrCoulomb (φ x) 0 (σ x) := by simpa [InMohrCoulomb] using hS
  simpa [InMohrCoulomb] using theorem_5C_heterogeneous_cone_inclusion
    ⟨hp, hle.trans_lt hφ.2⟩ hφ hle (pc := 0) (by simp) hloc

/-! ## Lower bounds under the local Coulomb law -/

section Lower

variable {ρmin μmax : ℝ}
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall)
      σ (fun x => (ρ x * g) • eZ) t)
    (hH : 0 < H) (hHZ : H < Z0) (hg : 0 < g)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hμ : 0 ≤ μmax) (hs : α + Real.arctan μmax < Real.pi / 2)
    (hμh : muHop α (Real.arctan μmax) < 1 / Real.tan φmax)
    (hρ : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), ρmin ≤ ρ x)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hμw : ∀ᵐ x ∂μWall, μw x ≤ μmax)
    (hw : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hCoulomb : ∀ᵐ x ∂μWall,
      let n := hopperWallNormal α x
      let σnn := dotProduct n (t x)
      vec3Norm (t x - σnn • n) ≤ μw x * σnn)
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t = 0)

include h hH hHZ hg hφ hα hμ hs hμh hρ hMC hμw hw hCoulomb hM0

/-- Theorem 5C(i), formula (3A). The Coulomb bound at the local coefficient
controls the entire tangential traction, including circumferential shear.
The sign of the normal traction follows from the bulk cone. -/
theorem theorem_5C_hopper_lower_coulomb :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let δ := Real.arctan μmax
    let m := mHopPlus φmax α δ
    bottomForce (disk2 R1) H t - (muHop α δ / R1) * bottomMoment (disk2 R1) H t ≥
      (R1 / R0) ^ m * topSurcharge (disk2 R0) t +
      (ρmin * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0) := by
  have htrace := hopper_wall_trace h hHZ hα hφ (hopper_bulk_at_max hφ hMC)
    (hw.mono fun _ hx => ⟨hx.1.2, hx.2⟩)
  refine theorem_5C_hopper_lower hH hHZ hg hφ hα hμ hs hμh h.gg hρ hMC hμw ?_ hM0
    (hopper_density_integrable h hg) h.stress h.traction
  filter_upwards [hw, htrace, hCoulomb] with x ⟨hz, hr⟩ ht hc
  have hx := hopper_wall_radius_pos hHZ hα hz.2 hr
  obtain ⟨htr, htz⟩ := hopper_wall_moment_projections (t x) hx hr
  refine ⟨hz, hr, dotProduct (hopperWallNormal α x) (t x),
    dotProduct (hopperWallTangent α x) (t x), ht.1, htr, htz, le_trans ?_ hc⟩
  rw [hopper_wall_shear_norm α hx, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Theorem 5C(i) for a frictional outlet. The bulk angle caps the outlet
coefficient, and no subcriticality condition is needed for this bound. -/
theorem theorem_5C_hopper_rough_lower {μb : ℝ}
    (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict (disk2 (hopperRadius Z0 α H)),
      vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let δ := Real.arctan μmax
    let m := mHopPlus φmax α δ
    (1 + muHop α δ * min μb (Real.tan φmax))⁻¹ *
        ((R1 / R0) ^ m * topSurcharge (disk2 R0) t +
          (ρmin * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) ≤
      bottomForce (disk2 R1) H t := by
  intro R0 R1 δ m
  have hR1 : 0 < R1 := mul_pos (sub_pos.mpr hHZ) (tan_pos_of_mem_Ioo hα)
  have hh : 0 < muHop α δ := tan_pos_of_mem_Ioo
    ⟨add_pos_of_pos_of_nonneg hα.1 (Real.arctan_nonneg.mpr hμ), hs⟩
  have hden : 0 < 1 + muHop α δ * min μb (Real.tan φmax) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hh.le (le_min hb (tan_pos_of_mem_Ioo hφ).le))
  have hM := hopper_moment h hH.le hHZ hφ hα (hw.mono fun _ hx => hx.1.2)
    (hopper_bulk_at_max hφ hMC) hb hfr
  refine (inv_mul_le_iff₀ hden).mpr (le_trans ?_ (hopper_corrected_force_le hR1 hh.le hM))
  exact theorem_5C_hopper_lower_coulomb h hH hHZ hg hφ hα hμ hs hμh hρ hMC hμw hw hCoulomb hM0

end Lower

/-! ## Upper bounds under mobilized downward slip -/

section Upper

variable {ρmax μmin : ℝ}
    (h : Body (hopperDomain Z0 H α) (hopperBoundaryMeasure Z0 H α μWall)
      σ (fun x => (ρ x * g) • eZ) t)
    (hH : 0 < H) (hHZ : H < Z0) (hg : 0 < g)
    (hφ : 0 < φmax ∧ φmax < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hμ : 0 ≤ μmin) (hs : α + Real.arctan μmin < Real.pi / 2)
    (hsec : 1 / Real.cos α < 2 / Real.sin φmax - 1)
    (hρ : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), ρ x ≤ ρmax)
    (hMC : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α),
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulombZero (φ x) (σ x))
    (hμw : ∀ᵐ x ∂μWall, μmin ≤ μw x)
    (hw : ∀ᵐ x ∂μWall, x 2 ∈ Icc 0 H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hmob : ∀ᵐ x ∂μWall, dotProduct (hopperWallTangent α x) (t x) =
      μw x * dotProduct (hopperWallNormal α x) (t x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t = 0)

include h hH hHZ hg hφ hα hμ hs hsec hρ hMC hμw hw hmob hM0

/-- Theorem 5C(iii), formula (3B). Only the minimum coefficient enters the
angle restriction. Mobilization uses the actual local coefficient, including
points where the pressure vanishes. -/
theorem theorem_5C_hopper_upper_mobilized :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let δ := Real.arctan μmin
    let m := mHopMinus φmax α δ
    bottomForce (disk2 R1) H t - (muHop α δ / R1) * bottomMoment (disk2 R1) H t ≤
      (R1 / R0) ^ m * topSurcharge (disk2 R0) t +
      (ρmax * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0) := by
  have htrace := hopper_wall_trace h hHZ hα hφ (hopper_bulk_at_max hφ hMC)
    (hw.mono fun _ hx => ⟨hx.1.2, hx.2⟩)
  refine theorem_5C_hopper_upper hH hHZ hg hφ hα hμ hs hsec h.gg hρ hMC hμw ?_ hM0
    (hopper_density_integrable h hg) h.stress h.traction
  filter_upwards [hw, htrace, hmob] with x ⟨hz, hr⟩ ht hm
  have hx := hopper_wall_radius_pos hHZ hα hz.2 hr
  obtain ⟨htr, htz⟩ := hopper_wall_moment_projections (t x) hx hr
  exact ⟨hz, hr, dotProduct (hopperWallNormal α x) (t x),
    dotProduct (hopperWallTangent α x) (t x), ht.1, htr, htz, hm⟩

/-- Theorem 5C(iii) for a subcritical frictional outlet. Subcriticality uses
the minimum wall coefficient and the effective outlet coefficient. -/
theorem theorem_5C_hopper_rough_upper {μb : ℝ}
    (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict (disk2 (hopperRadius Z0 α H)),
      vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2)
    (hsub : muHop α (Real.arctan μmin) * min μb (Real.tan φmax) < 1) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let δ := Real.arctan μmin
    let m := mHopMinus φmax α δ
    bottomForce (disk2 R1) H t ≤
      (1 - muHop α δ * min μb (Real.tan φmax))⁻¹ *
        ((R1 / R0) ^ m * topSurcharge (disk2 R0) t +
          (ρmax * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) := by
  intro R0 R1 δ m
  have hR1 : 0 < R1 := mul_pos (sub_pos.mpr hHZ) (tan_pos_of_mem_Ioo hα)
  have hh : 0 < muHop α δ := tan_pos_of_mem_Ioo
    ⟨add_pos_of_pos_of_nonneg hα.1 (Real.arctan_nonneg.mpr hμ), hs⟩
  have hM := hopper_moment h hH.le hHZ hφ hα (hw.mono fun _ hx => hx.1.2)
    (hopper_bulk_at_max hφ hMC) hb hfr
  refine theorem_3_2_subcritical_hopper_upper hR1 hh.le hsub hM ?_
  exact theorem_5C_hopper_upper_mobilized h hH hHZ hg hφ hα hμ hs hsec hρ hMC hμw hw hmob hM0

end Upper

end GranularArching
