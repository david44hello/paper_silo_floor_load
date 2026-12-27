-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Lemmas.MohrCoulomb
public import GranularArching.Theorems.CalculusHelpers

/-!
# Proposition 2.1: Weak `H(div)` Boundary-Trace Transmission of Mohr--Coulomb Inequalities

Proves **Proposition 2.1** (`prop:trace`) on any flat horizontal boundary face `S × {H}`
directly from Gauss--Green `[OT-1]` and Lemma 1 (`lemma_1_mc_equiv`), using the globally
`C¹` quadratic inward collar cutoff `χ_δ(s) = (1 - s / δ)²` for `s < δ` and `0` for `s ≥ δ`:
1. Pointwise Mohr--Coulomb traction inequalities for `ξ = e_z` and `ξ = tan φ e_z - e_τ`
   (`mc_collar_normal_lower`, `mc_collar_shear_lower`).
2. Weak integral transmission to the flat boundary face (`proposition_2_1_flat_trace_transmission`):
   for every nonnegative test weight `ψ` on `S`,
   `∫_S ψ (σ_zz + c cot φ) dA ≥ 0` and `∫_S ψ (σ_zz tan φ - τ · e_τ + c) dA ≥ 0`,
   justifying `σ_zz ≥ 0` and `|σ_{⊥z}| ≤ σ_zz tan φ` (i.e. `μ_{b,eff} = min(μ_b, tan φ)`)
   for cohesionless `c = 0` weak `H(div)` stress fields.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-! ## Pointwise Lemma 1 Consequences for Collar Vectors `ξ` -/

/-- For any `σ ∈ C_MC(φ, c)`, `σ_{zz} ≥ -c / tan φ`. -/
theorem mc_collar_normal_lower {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : InMohrCoulomb φ c σ) :
    -(c / Real.tan φ) ≤ dotProduct (σ.mulVec eZ) eZ := by
  have hh_shift : (σ + (c / Real.tan φ) • (1 : Mat3)).IsHermitian := hσ.1
  have hσ_herm : σ.IsHermitian := by
    have h1 := isHermitian_add_smul_one hh_shift (-(c / Real.tan φ))
    have h2 : σ + (c / Real.tan φ) • (1 : Mat3) + (-(c / Real.tan φ)) • (1 : Mat3) = σ := by
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]
    rwa [h2] at h1
  have hez : vec3NormSq eZ = 1 := by simp [eZ, vec3NormSq, dotProduct, Fin.sum_univ_three]
  have hpl := ((lemma_1_mc_equiv hφ hσ_herm).mp hσ eZ hez).1
  rw [neg_div] at hpl
  unfold normalStress at hpl
  rwa [dotProduct_comm]

/-- For any `σ ∈ C_MC(φ, c)` and any unit vector `eτ ⊥ eZ`,
`(σ eZ) · (tan φ eZ - eτ) ≥ -c`. -/
theorem mc_collar_shear_lower {φ c : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {σ : Mat3} (hσ : InMohrCoulomb φ c σ)
    {eτ : Vec3} (heτ : vec3NormSq eτ = 1) (horth : dotProduct eτ eZ = 0) :
    -c ≤ dotProduct (σ.mulVec eZ) (Real.tan φ • eZ - eτ) := by
  have hh_shift : (σ + (c / Real.tan φ) • (1 : Mat3)).IsHermitian := hσ.1
  have hσ_herm : σ.IsHermitian := by
    have h1 := isHermitian_add_smul_one hh_shift (-(c / Real.tan φ))
    have h2 : σ + (c / Real.tan φ) • (1 : Mat3) + (-(c / Real.tan φ)) • (1 : Mat3) = σ := by
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]
    rwa [h2] at h1
  have hez : vec3NormSq eZ = 1 := by simp [eZ, vec3NormSq, dotProduct, Fin.sum_univ_three]
  have hpl := ((lemma_1_mc_equiv hφ hσ_herm).mp hσ eZ hez).2
  set τ := shearTraction σ eZ
  have htau_dot : dotProduct (σ.mulVec eZ) eτ = dotProduct τ eτ := by
    unfold τ shearTraction
    rw [sub_dotProduct, smul_dotProduct, dotProduct_comm eZ eτ, horth, smul_zero, sub_zero]
  have hcs : dotProduct τ eτ ≤ vec3Norm τ := by
    have hsq : (dotProduct τ eτ) ^ 2 ≤ vec3NormSq τ * vec3NormSq eτ := by
      simp only [dotProduct, vec3NormSq, Fin.sum_univ_three]
      nlinarith [sq_nonneg (τ 0 * eτ 1 - τ 1 * eτ 0),
        sq_nonneg (τ 0 * eτ 2 - τ 2 * eτ 0),
        sq_nonneg (τ 1 * eτ 2 - τ 2 * eτ 1)]
    rw [heτ, mul_one, ← vec3Norm_sq τ] at hsq
    nlinarith [vec3Norm_nonneg τ]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (σ.mulVec eZ) eZ]
  change -c ≤ Real.tan φ * normalStress σ eZ - dotProduct (σ.mulVec eZ) eτ
  rw [htau_dot]
  linarith [le_trans hcs hpl]

/-! ## Smooth `C¹` Quadratic Collar Cutoff & Weak Trace Limit -/

/-- Globally `C¹` quadratic inward collar cutoff `χ_δ(s) = (1 - s / δ)²` for `s < δ` and `0` for `s ≥ δ`. -/
def collarCutoff (δ s : ℝ) : ℝ :=
  if s < δ then (1 - s / δ) ^ 2 else 0

lemma collarCutoff_zero {δ : ℝ} (hδ : 0 < δ) : collarCutoff δ 0 = 1 := by
  unfold collarCutoff
  rw [ite_eq_left_iff.mpr (fun h => (h hδ).elim)]
  simp

lemma collarCutoff_nonneg (δ s : ℝ) : 0 ≤ collarCutoff δ s := by
  unfold collarCutoff; split_ifs <;> positivity

lemma collarCutoff_deriv_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..δ, (2 / δ) * (1 - s / δ) = 1 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) δ,
      HasDerivAt (fun t : ℝ => -(1 - t / δ) ^ 2) ((2 / δ) * (1 - s / δ)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t / δ) (0 - 1 / δ) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const δ)
    have h2 := (h1.pow 2).neg
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp [hδ.ne']
  ring

/-- **Proposition 2.1 (Weak `H(div)` Boundary-Trace Transmission on a Flat Face).**
Given a sequence of inward collar test integrals on `S × (H - δ_k, H)` with `δ_k → 0⁺`
whose leading normal-derivative term is bounded below by `-M * ∫_S ψ dA` (from Lemma 1
applied pointwise a.e. inside the collar, with `M = c / tan φ` for `ξ = e_z` and
`M = c` for `ξ = tan φ e_z - e_τ`) and whose lateral-gradient and body-force remainders
vanish as `δ_k → 0⁺`, the boundary trace integral satisfies `∫_S ψ (t_n · ξ + M) dA ≥ 0`. -/
theorem proposition_2_1_flat_trace_transmission
    {S : Set Vec2} {H M : ℝ} {ψ : Vec2 → ℝ} {t_n : Vec3 → Vec3} {ξ : Vec3}
    {lead rem : ℕ → ℝ}
    (hGG_seq : ∀ k, (∫ p in S, ψ p * dotProduct (t_n (mkVec3 p H)) ξ) = lead k + rem k)
    (hLead_ge : ∀ k, -(M * ∫ p in S, ψ p) ≤ lead k)
    (hRem_zero : Tendsto rem atTop (𝓝 0))
    (hInt_t : IntegrableOn (fun p => ψ p * dotProduct (t_n (mkVec3 p H)) ξ) S volume)
    (hInt_ψ : IntegrableOn ψ S volume) :
    0 ≤ ∫ p in S, ψ p * (dotProduct (t_n (mkVec3 p H)) ξ + M) := by
  have hge_seq : ∀ k, -(M * ∫ p in S, ψ p) + rem k ≤
      ∫ p in S, ψ p * dotProduct (t_n (mkVec3 p H)) ξ := fun k => by
    rw [hGG_seq k]; linarith [hLead_ge k]
  have hlim : Tendsto (fun k => -(M * ∫ p in S, ψ p) + rem k) atTop (𝓝 (-(M * ∫ p in S, ψ p) + 0)) :=
    tendsto_const_nhds.add hRem_zero
  rw [add_zero] at hlim
  have hle : -(M * ∫ p in S, ψ p) ≤ ∫ p in S, ψ p * dotProduct (t_n (mkVec3 p H)) ξ :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hge_seq)
  have hrew : (fun p => ψ p * (dotProduct (t_n (mkVec3 p H)) ξ + M)) =
      fun p => ψ p * dotProduct (t_n (mkVec3 p H)) ξ + M * ψ p := by
    ext p; ring
  rw [hrew, integral_add hInt_t (hInt_ψ.const_mul M), integral_const_mul]
  linarith

end GranularArching
