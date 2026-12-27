-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.TraceTesting

/-!
# Boundary transmission for a weak Mohr–Coulomb stress

Use a countable family of constant vectors projected onto the tangent plane.
The resulting scalar inequalities recover both the sign of the pressure and
the entire tangential norm bound. No pointwise boundary values of the matrix
are required.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- The cohesionless pressure and shear inequalities for a traction. -/
def ConeTrace (φ : ℝ) (n t : Vec3) : Prop :=
  0 ≤ dotProduct n t ∧
  vec3Norm (t - dotProduct n t • n) ≤ dotProduct n t * Real.tan φ

private def dualTest (φ : ℝ) (n d : Vec3) : Vec3 :=
  (Real.tan φ * vec3Norm d + dotProduct d n) • n - d

private theorem dualTest_pair (φ : ℝ) (n d t : Vec3) :
    dotProduct (dualTest φ n d) t =
    vec3Norm d * (dotProduct n t * Real.tan φ) - dotProduct d (t - dotProduct n t • n) := by
  rw [dualTest, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

private theorem dualTest_nonneg {φ : ℝ} {n t : Vec3} (ht : ConeTrace φ n t) (d : Vec3) :
    0 ≤ dotProduct (dualTest φ n d) t := by
  rw [dualTest_pair, sub_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.2 (vec3Norm_nonneg d))
  generalize t - dotProduct n t • n = u
  have he : (dotProduct d u) ^ 2 ≤ (vec3Norm d * vec3Norm u) ^ 2 := by
    rw [mul_pow, vec3Norm_sq, vec3Norm_sq]
    simp only [vec3NormSq, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (d 0 * u 1 - d 1 * u 0), sq_nonneg (d 0 * u 2 - d 2 * u 0),
      sq_nonneg (d 1 * u 2 - d 2 * u 1)]
  exact le_of_sq_le_sq he (mul_nonneg (vec3Norm_nonneg d) (vec3Norm_nonneg u))

private theorem coneTrace_of_dual {φ : ℝ} {n t : Vec3} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hn : vec3NormSq n = 1) (h : ∀ d, 0 ≤ dotProduct (dualTest φ n d) t) :
    ConeTrace φ n t := by
  have hn1 : vec3Norm n = 1 := by rw [vec3Norm, hn, Real.sqrt_one]
  have h0 := h n
  rw [dualTest_pair, hn1, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    show dotProduct n n = 1 from hn] at h0
  have hp : 0 ≤ dotProduct n t * Real.tan φ := by linarith
  refine ⟨nonneg_of_mul_nonneg_left hp (tan_pos_of_mem_Ioo hφ), ?_⟩
  let u := t - dotProduct n t • n
  have hu := h u
  rw [dualTest_pair, show t - dotProduct n t • n = u from rfl,
    show dotProduct u u = vec3Norm u ^ 2 from (vec3Norm_sq u).symm] at hu
  change vec3Norm u ≤ _
  by_cases hzero : vec3Norm u = 0
  · exact hzero.symm ▸ hp
  · exact le_of_mul_le_mul_left (by nlinarith) ((vec3Norm_nonneg u).lt_of_ne (Ne.symm hzero))

/-- A smooth defining function and a cutoff localizing its normal.
Only where the cutoff is positive is the gradient required to be a
nonnegative multiple of a unit normal. The level set is s = 0. -/
structure SupportingChart (Ω : Set Vec3) (μ : Measure Vec3) where
  s : Vec3 → ℝ
  n : Vec3 → Vec3
  w : Vec3 → ℝ
  hs : ContDiff ℝ 1 s
  hn : ContDiff ℝ 1 n
  hw : ContDiff ℝ 1 w
  hw0 : ∀ x, 0 ≤ w x
  inside : ∀ᵐ x ∂volume.restrict Ω, s x < 0
  outside : ∀ᵐ x ∂μ, s x ≤ 0
  unit : ∀ x, 0 < w x → vec3NormSq (n x) = 1
  gradient : ∀ᵐ x ∂volume.restrict Ω, 0 < w x → ∃ a : ℝ, 0 ≤ a ∧ levelGrad s x = a • n x

variable {Ω : Set Vec3} {μ : Measure Vec3} {σ : Vec3 → Mat3}
    {b t : Vec3 → Vec3} {φ : ℝ}

private theorem trace_chart_dual [IsFiniteMeasure μ] (C : SupportingChart Ω μ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) (d : Vec3) :
    ∀ᵐ x ∂μ, C.s x = 0 → 0 < C.w x → 0 ≤ dotProduct (dualTest φ (C.n x) d) (t x) := by
  let v := fun x => C.w x • dualTest φ (C.n x) d
  have hv : ContDiff ℝ 1 v := by
    have hn := C.hn
    have hw := C.hw
    simp only [v, dualTest, dotProduct, Fin.sum_univ_three]
    fun_prop
  have flux : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ dotProduct (v x) ((σ x).mulVec (levelGrad C.s x)) := by
    filter_upwards [hMC, C.gradient] with x hx hg
    by_cases hw : C.w x = 0
    · simp [v, hw]
    have hp := (C.hw0 x).lt_of_ne (Ne.symm hw)
    obtain ⟨a,ha,he⟩ := hg hp
    have ht : ConeTrace φ (C.n x) ((σ x).mulVec (C.n x)) :=
      (lemma_1_mc_equiv_zero hφ hx.1).mp hx (C.n x) (C.unit x hp)
    dsimp only [v]
    rw [he, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_nonneg hp.le (mul_nonneg ha (dualTest_nonneg ht d))
  filter_upwards [trace_level_nonneg hGG hI C.hs C.inside C.outside hv flux] with x hx
  intro he hp
  have h := hx he
  dsimp only [v] at h
  rw [smul_dotProduct, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hp

/-- Proposition 2.1 for cohesionless stresses on one smooth chart. -/
theorem trace_on_chart [IsFiniteMeasure μ] (C : SupportingChart Ω μ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) :
    ∀ᵐ x ∂μ, C.s x = 0 → 0 < C.w x → ConeTrace φ (C.n x) (t x) := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense Vec3
  have hcommon : ∀ᵐ x ∂μ, ∀ d ∈ S, C.s x = 0 → 0 < C.w x →
      0 ≤ dotProduct (dualTest φ (C.n x) d) (t x) :=
    (ae_ball_iff hS).mpr fun d _ => trace_chart_dual C hφ hGG hI hMC d
  filter_upwards [hcommon] with x hx
  intro he hw
  apply coneTrace_of_dual hφ (C.unit x hw)
  have hc : IsClosed {d | 0 ≤ dotProduct (dualTest φ (C.n x) d) (t x)} := by
    apply isClosed_le continuous_const
    simp only [dualTest, vec3Norm, vec3NormSq, dotProduct, Fin.sum_univ_three]
    fun_prop
  exact fun d => closure_minimal (fun a ha => hx a ha he hw) hc (hd d)


/-- Proposition 2.1 on a countable union of supporting patches, up to surface-null sets. -/
theorem trace_on_cover [IsFiniteMeasure μ] {ν : Measure Vec3} (hν : ν ≤ μ)
    {N : Vec3 → Vec3} (C : ℕ → SupportingChart Ω μ)
    (hcover : ∀ᵐ x ∂ν, ∃ i, (C i).s x = 0 ∧ 0 < (C i).w x ∧ (C i).n x = N x)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) :
    ∀ᵐ x ∂ν, ConeTrace φ (N x) (t x) := by
  have hall : ∀ᵐ x ∂μ, ∀ i, (C i).s x = 0 → 0 < (C i).w x →
      ConeTrace φ ((C i).n x) (t x) :=
    ae_all_iff.mpr fun i => trace_on_chart (C i) hφ hGG hI hMC
  filter_upwards [hcover, hall.filter_mono (ae_mono hν)] with x hx h
  obtain ⟨i, he, hp, hn⟩ := hx
  rw [← hn]
  exact h i he hp

/-- Horizontal plane with either choice of orientation. -/
def horizontalChart (H a : ℝ) (ha : a ^ 2 = 1)
    (hi : ∀ᵐ x ∂volume.restrict Ω, a * (x 2 - H) < 0)
    (ho : ∀ᵐ x ∂μ, a * (x 2 - H) ≤ 0) : SupportingChart Ω μ where
  s := fun x => a * (x 2 - H)
  n := fun _ => a • eZ
  w := fun _ => 1
  hs := by fun_prop
  hn := contDiff_const
  hw := contDiff_const
  hw0 := fun _ => zero_le_one
  inside := hi
  outside := ho
  unit := by
    intro x _
    simpa [vec3NormSq, dotProduct, Fin.sum_univ_three, eZ, sq] using ha
  gradient := by
    filter_upwards with x
    intro _
    refine ⟨1, zero_le_one, ?_⟩
    have hf := ((hasFDerivAt_coord 2 x).sub_const H).const_mul a
    rw [one_smul]
    ext j
    unfold levelGrad
    rw [hf.fderiv]
    change a * ((Pi.single j 1 : Vec3) (2 : Fin 3)) = a * eZ j
    fin_cases j <;> simp [eZ]

/-- Weak transmission at a flat horizontal face. Pressure takes the orientation
of the outward normal, while the horizontal shear norm does not. -/
theorem trace_horizontal [IsFiniteMeasure μ] {D : Set Vec2} {H a : ℝ}
    (ha : a ^ 2 = 1) (hD : siloBotMeasure D H ≤ μ)
    (hi : ∀ᵐ x ∂volume.restrict Ω, a * (x 2 - H) < 0)
    (ho : ∀ᵐ x ∂μ, a * (x 2 - H) ≤ 0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) :
    ∀ᵐ p ∂volume.restrict D, 0 ≤ a * t (mkVec3 p H) 2 ∧
      vec2Norm (horiz (t (mkVec3 p H))) ≤ a * t (mkVec3 p H) 2 * Real.tan φ := by
  have h := trace_on_chart (horizontalChart H a ha hi ho) hφ hGG hI hMC
  have hm := ae_of_ae_map (μ := volume.restrict D) (measurable_mkVec3_const H).aemeasurable
    (h.filter_mono (ae_mono hD))
  filter_upwards [hm] with p hp
  have hh : ConeTrace φ (a • eZ) (t (mkVec3 p H)) := hp (by simp [horizontalChart, mkVec3]) zero_lt_one
  generalize t (mkVec3 p H) = u at hh ⊢
  have he : dotProduct (a • eZ) u = a * u 2 := by simp [dotProduct, Fin.sum_univ_three, eZ]
  have hz : a * u 2 * a = u 2 := by linear_combination u 2 * ha
  unfold ConeTrace at hh
  rw [he] at hh
  simpa [vec3Norm, vec3NormSq, vec2Norm, vec2NormSq, horiz, eZ, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, hz] using hh

end GranularArching
