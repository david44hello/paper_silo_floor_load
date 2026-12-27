-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Theorems.SiloUpper
public import GranularArching.Theorems.DruckerPrager

/-!
# Theorem 5A & 5C: Arbitrary-Shape 3D Trapdoors & Spatially Heterogeneous Media

Proves:
- **Theorem 5(5A)** (`theorem_5A_trapdoor_floor`, `theorem_5A_trapdoor_chimney_ceiling`):
  friction-independent depth-saturating eikonal floor for arbitrary bounded Lipschitz
  horizontal trapdoors `B`, and mobilized vertical shear-chimney Terzaghi upper bound.
- **Theorem 5(5C)** (`theorem_5C_heterogeneous_cone_inclusion`, `theorem_5C_cone_optimality`,
  `theorem_5C_heterogeneous_roof_bound`): sharp spatially heterogeneous Mohr--Coulomb cone
  inclusion `C_MC(φ(x), c(x)) ⊆ C_MC(φ_max, c_eff)` with `c_eff = tan φ_max * ess_sup(c cot φ)`,
  isotropic-vertex optimality witness, and tight continuous-roof eikonal integrand bound.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching

/-! ## Theorem 5(5A): Arbitrary-Shape 3D Terzaghi Trapdoor -/

/-- **Theorem 5(5A) Part 1 (Arbitrary-Shape 3D Terzaghi Trapdoor Eikonal Floor, Eq. `eq:thm5A`).**
Applies Theorem 1(1B) directly to the interior eikonal solid `K_E(B) ⊂ B × (0, H)` above
any bounded Lipschitz trapdoor `B`, requiring zero assumptions on overburden geometry outside
`B × (0, H)` or on trapdoor floor friction. -/
theorem theorem_5A_trapdoor_floor
    {B : Set Vec2} {H ρ g φ c : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hB_meas : MeasurableSet B) (hB_fin : volume B ≠ ⊤)
    (hEik : HasEikonalRoofRepresentation B H φ c σ (fun _ => (ρ * g) • eZ) t_n)
    (hInt_div : IntegrableOn (fun _ => dotProduct eZ ((ρ * g) • eZ)) (eikonalSolid B H φ) volume)
    (hInt_bdy : Integrable (fun x => dotProduct eZ (t_n x)) (eikonalBoundaryMeasure B H φ)) :
    bottomForce B H t_n ≥
      ρ * g * (∫ p in B, eikonalHeight B H φ p) +
      (∫ p in eikonalCapProj B H φ, -(t_n (mkVec3 p 0) 2)) -
      (c / Real.tan φ) * volume.real (eikonalRoofProj B H φ) :=
  theorem_1B_eikonal_floor hH hφ hB_meas hB_fin hEik hInt_div hInt_bdy

/-- **Theorem 5(5A) Part 2 (Mobilized Vertical Shear-Chimney Terzaghi Ceiling).**
Applies Theorem 2(2A) verbatim to the overburden prism `B × (0, H)` with chimney mobilization
coefficient `μ_mob > 0`, `σ_nn ≥ 0`, `σ_nz = μ_mob σ_nn`, and `σ_nt = 0` on `∂B × (0, H)`. -/
theorem theorem_5A_trapdoor_chimney_ceiling
    {B : Set Vec2} {μ_perim : Measure Vec2} {H ρ g φ μmob Hsup Rmax : ℝ}
    {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3} {nWall : Vec2 → Vec2}
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hμmob : 0 < μmob) (hHsup : 0 < Hsup) (hR : 0 ≤ Rmax)
    (hB_meas : MeasurableSet B) (hB_fin : volume B ≠ ⊤)
    (hdom : ∀ p ∈ B, vec2Norm p ≤ Rmax)
    (hGG : SatisfiesGaussGreen (siloDomain B H) (siloBoundaryMeasure B μ_perim H)
      σ (fun _ => (ρ * g) • eZ) t_n)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain B H), InMohrCoulombZero φ (σ x))
    (hChimney : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let p := pz.1
      let n := nWall p
      let t := horizTangent n
      let tr := t_n (mkVec3 p pz.2)
      let σnn := dotProduct n (horiz tr)
      let σnt := dotProduct t (horiz tr)
      let σnz := tr 2
      let h := dotProduct p n
      vec2NormSq n = 1 ∧ 0 ≤ σnn ∧
      σnz = μmob * σnn ∧ σnt = 0 ∧ h ≤ Hsup)
    (hM0 : topMoment B t_n = 0)
    (hInt1_div : IntegrableOn (fun x => dotProduct (Real.exp (2 * (μmob / Hsup) * K_minus φ ((μmob / Hsup) * Rmax) * x 2) • eZ) ((ρ * g) • eZ)) (siloDomain B H) volume)
    (hInt1_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => Real.exp (2 * (μmob / Hsup) * K_minus φ ((μmob / Hsup) * Rmax) * y 2) • eZ) x) (σ x)) (siloDomain B H) volume)
    (hInt1_bdy : Integrable (fun x => dotProduct (Real.exp (2 * (μmob / Hsup) * K_minus φ ((μmob / Hsup) * Rmax) * x 2) • eZ) (t_n x)) (siloBoundaryMeasure B μ_perim H))
    (hInt2_div : IntegrableOn (fun x => dotProduct (((μmob / Hsup) * Real.exp (2 * (μmob / Hsup) * K_minus φ ((μmob / Hsup) * Rmax) * x 2)) • horizVec3 (horiz x)) ((ρ * g) • eZ)) (siloDomain B H) volume)
    (hInt2_grad : IntegrableOn (fun x => frobInner (gradVec (fun y => ((μmob / Hsup) * Real.exp (2 * (μmob / Hsup) * K_minus φ ((μmob / Hsup) * Rmax) * y 2)) • horizVec3 (horiz y)) x) (σ x)) (siloDomain B H) volume)
    (hInt2_bdy : Integrable (fun x => dotProduct (((μmob / Hsup) * Real.exp (2 * (μmob / Hsup) * K_minus φ ((μmob / Hsup) * Rmax) * x 2)) • horizVec3 (horiz x)) (t_n x)) (siloBoundaryMeasure B μ_perim H)) :
    let lamB := μmob / Hsup
    let β := 2 * lamB * K_minus φ (lamB * Rmax)
    bottomForce B H t_n - lamB * bottomMoment B H t_n ≤
      topSurcharge B t_n * Real.exp (-β * H) + ρ * g * volume.real B * expQuot β H := by
  have hWall : ∀ᵐ pz ∂(μ_perim.prod (volume.restrict (Ioo (0 : ℝ) H))),
      let p := pz.1
      let n := nWall p
      let t := horizTangent n
      let tr := t_n (mkVec3 p pz.2)
      let σnn := dotProduct n (horiz tr)
      let σnt := dotProduct t (horiz tr)
      let σnz := tr 2
      let h := dotProduct p n
      vec2NormSq n = 1 ∧ 0 ≤ σnn ∧
      Real.sqrt (σnz ^ 2 + σnt ^ 2) ≤ μmob * σnn ∧
      σnz = μmob * σnn ∧ h ≤ Hsup := by
    filter_upwards [hChimney] with pz ⟨hn1, hσnn, hmob, hnt0, hh⟩
    refine ⟨hn1, hσnn, ?_, hmob, hh⟩
    rw [hmob, hnt0, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq (mul_nonneg hμmob.le hσnn)]
  exact theorem_2A_mobilized_envelope hH hφ hμmob hHsup hR hB_meas hB_fin hdom hGG hMC hWall hM0
    hInt1_div hInt1_grad hInt1_bdy hInt2_div hInt2_grad hInt2_bdy

/-! ## Theorem 5(5C): Spatially Heterogeneous and Layered Granular Media -/

/-- **Theorem 5(5C) (Sharp Heterogeneous Mohr--Coulomb Cone Inclusion).**
If `0 < φ_loc ≤ φ_max < π/2`, `c_loc ≥ 0`, and `c_loc / tan φ_loc ≤ p_c`, then with
`c_eff := p_c * tan φ_max`, every tensor `σ ∈ C_MC(φ_loc, c_loc)` belongs to
`C_MC(φ_max, c_eff)`. In particular, when `c_loc = 0` and `p_c = 0`,
`C_MC(φ_loc, 0) ⊆ C_MC(φ_max, 0)`. -/
theorem theorem_5C_heterogeneous_cone_inclusion
    {φloc φmax cloc pc : ℝ}
    (hφloc : 0 < φloc ∧ φloc < Real.pi / 2)
    (hφmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hφ_le : φloc ≤ φmax)
    (hpc : cloc / Real.tan φloc ≤ pc)
    {σ : Mat3} (hσ : InMohrCoulomb φloc cloc σ) :
    InMohrCoulomb φmax (pc * Real.tan φmax) σ := by
  have htan_loc := tan_pos_of_mem_Ioo hφloc
  have htan_max := tan_pos_of_mem_Ioo hφmax
  have htan_le : Real.tan φloc ≤ Real.tan φmax := by
    rcases eq_or_lt_of_le hφ_le with rfl | hlt
    · exact le_rfl
    · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hφloc.2⟩
        ⟨by linarith [Real.pi_pos], hφmax.2⟩ hlt).le
  have hh_shift : (σ + (cloc / Real.tan φloc) • (1 : Mat3)).IsHermitian := hσ.1
  have hσ_herm : σ.IsHermitian := by
    have h1 := isHermitian_add_smul_one hh_shift (-(cloc / Real.tan φloc))
    have h2 : σ + (cloc / Real.tan φloc) • (1 : Mat3) + (-(cloc / Real.tan φloc)) • (1 : Mat3) = σ := by
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]
    rwa [h2] at h1
  have hplane_loc := (lemma_1_mc_equiv hφloc hσ_herm).mp hσ
  rw [lemma_1_mc_equiv hφmax hσ_herm]
  intro n hn
  obtain ⟨hnn_loc, htau_loc⟩ := hplane_loc n hn
  have hpc_eq : -(pc * Real.tan φmax) / Real.tan φmax = -pc := by
    field_simp [htan_max.ne']
  rw [hpc_eq]
  have hs_nn : 0 ≤ normalStress σ n + cloc / Real.tan φloc := by
    rw [neg_div] at hnn_loc; linarith
  have hs_le : normalStress σ n + cloc / Real.tan φloc ≤ normalStress σ n + pc := by linarith
  refine ⟨by linarith, ?_⟩
  have hmul1 : normalStress σ n * Real.tan φloc + cloc =
      (normalStress σ n + cloc / Real.tan φloc) * Real.tan φloc := by
    field_simp [htan_loc.ne']
  have hmul2 : (normalStress σ n + pc) * Real.tan φmax =
      normalStress σ n * Real.tan φmax + pc * Real.tan φmax := by ring
  calc vec3Norm (shearTraction σ n)
      ≤ (normalStress σ n + cloc / Real.tan φloc) * Real.tan φloc := by rwa [← hmul1]
    _ ≤ (normalStress σ n + cloc / Real.tan φloc) * Real.tan φmax :=
        mul_le_mul_of_nonneg_left htan_le hs_nn
    _ ≤ (normalStress σ n + pc) * Real.tan φmax :=
        mul_le_mul_of_nonneg_right hs_le htan_max.le
    _ = normalStress σ n * Real.tan φmax + pc * Real.tan φmax := hmul2

/-- **Optimality of `c_eff` in Theorem 5(5C)**:
the isotropic tensile vertex `σ = -(c_loc / tan φ_loc) I` lies in `C_MC(φ_loc, c_loc)`
and belongs to `C_MC(φ_max, c')` only if `c' ≥ (c_loc / tan φ_loc) tan φ_max`. -/
theorem theorem_5C_cone_optimality
    {φloc φmax cloc c' : ℝ}
    (_hφloc : 0 < φloc ∧ φloc < Real.pi / 2)
    (hφmax : 0 < φmax ∧ φmax < Real.pi / 2) :
    let σv : Mat3 := (-(cloc / Real.tan φloc)) • (1 : Mat3)
    InMohrCoulomb φloc cloc σv ∧
    (InMohrCoulomb φmax c' σv → (cloc / Real.tan φloc) * Real.tan φmax ≤ c') := by
  intro σv
  have htan_max := tan_pos_of_mem_Ioo hφmax
  have hzero : σv + (cloc / Real.tan φloc) • (1 : Mat3) = 0 := by
    ext i j; simp [σv, Matrix.add_apply, Matrix.smul_apply]
  have hmem : InMohrCoulomb φloc cloc σv := by
    unfold InMohrCoulomb; rw [hzero]
    have h0h : (0 : Mat3).IsHermitian := by simp [Matrix.IsHermitian]
    refine ⟨h0h, fun i => ?_, fun i j => ?_⟩
    · have h := h0h.eigenvalues_eq_zero_iff.mpr rfl
      simp [congr_fun h i]
    · have h := h0h.eigenvalues_eq_zero_iff.mpr rfl
      simp [congr_fun h i, congr_fun h j]
  refine ⟨hmem, ?_⟩
  intro hmem'
  have hσv_herm : σv.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  have hplane := (lemma_1_mc_equiv hφmax hσv_herm).mp hmem' eZ
    (by simp [eZ, vec3NormSq, dotProduct, Fin.sum_univ_three])
  have hns : normalStress σv eZ = -(cloc / Real.tan φloc) := by
    simp [σv, normalStress, eZ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [hns] at hplane
  have h1 := hplane.1
  rw [neg_div] at h1
  have h2 : cloc / Real.tan φloc ≤ c' / Real.tan φmax := by linarith
  exact (le_div_iff₀ htan_max).mp h2

/-- **Tight Continuous-Roof Pointwise Bound in Theorem 5(5C) (Proof Step 2)**:
on the eikonal roof with outward normal `n_roof(φ_max, g)`, a local stress obeying
`|τ_n| ≤ σ_nn tan φ_loc + c_loc` with `φ_loc ≤ φ_max` satisfies
`(t_roof · e_z) ≤ sin φ_max * (c_loc / tan φ_loc)` (so multiplying by `csc φ_max`
gives the tight local integrand `c_loc cot φ_loc ≤ p_c`). -/
theorem theorem_5C_heterogeneous_roof_bound
    {φloc φmax cloc : ℝ}
    (hφloc : 0 < φloc ∧ φloc < Real.pi / 2)
    (hφmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hφ_le : φloc ≤ φmax)
    {g : Vec2} (hg : vec2NormSq g = 1)
    {tRoof : Vec3}
    (hnn_loc : -cloc / Real.tan φloc ≤ dotProduct (eikonalRoofNormal φmax g) tRoof)
    (htrac_loc : vec3Norm (tRoof - dotProduct (eikonalRoofNormal φmax g) tRoof • eikonalRoofNormal φmax g) ≤
      dotProduct (eikonalRoofNormal φmax g) tRoof * Real.tan φloc + cloc) :
    tRoof 2 ≤ Real.sin φmax * (cloc / Real.tan φloc) := by
  have htan_loc := tan_pos_of_mem_Ioo hφloc
  have htan_max := tan_pos_of_mem_Ioo hφmax
  have hc_max := cos_pos_of_mem_Ioo hφmax
  have htan_le : Real.tan φloc ≤ Real.tan φmax := by
    rcases eq_or_lt_of_le hφ_le with rfl | hlt
    · exact le_rfl
    · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hφloc.2⟩
        ⟨by linarith [Real.pi_pos], hφmax.2⟩ hlt).le
  set σnn := dotProduct (eikonalRoofNormal φmax g) tRoof
  have hs_nn : 0 ≤ σnn + cloc / Real.tan φloc := by rw [neg_div] at hnn_loc; linarith
  have htrac_max : vec3Norm (tRoof - σnn • eikonalRoofNormal φmax g) ≤
      σnn * Real.tan φmax + (cloc / Real.tan φloc) * Real.tan φmax := by
    have h1 : σnn * Real.tan φloc + cloc = (σnn + cloc / Real.tan φloc) * Real.tan φloc := by
      field_simp [htan_loc.ne']
    calc vec3Norm (tRoof - σnn • eikonalRoofNormal φmax g)
        ≤ (σnn + cloc / Real.tan φloc) * Real.tan φloc := by rwa [← h1]
      _ ≤ (σnn + cloc / Real.tan φloc) * Real.tan φmax :=
          mul_le_mul_of_nonneg_left htan_le hs_nn
      _ = σnn * Real.tan φmax + (cloc / Real.tan φloc) * Real.tan φmax := by ring
  have hbd := eikonal_roof_vertical_bound hφmax hg htrac_max
  have hsimp : (cloc / Real.tan φloc) * Real.tan φmax * Real.cos φmax =
      Real.sin φmax * (cloc / Real.tan φloc) := by
    rw [Real.tan_eq_sin_div_cos φmax, mul_assoc, div_mul_cancel₀ _ hc_max.ne', mul_comm]
  linarith

end GranularArching
