-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloUpper
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Theorem 2B. No unloaded self-locking from weak equilibrium

Extend by zero through a traction-free patch. A smooth radial test with a rapidly
decreasing weight propagates vanishing from a smaller concentric ball to a larger
one. This uses the cone bound directly on the given field, without mollification
or surface integrals on spheres.

Write `d = x - c`, `s = d · d` and take `v = f(s) • d`. Outside the empty ball
of radius `r`, the cone bound gives `trace σ ≤ k (d · σ d)` with
`k = (2 K_p + 1) / r²`. Choosing `f' ≤ -k f` makes the pairing at most
`-f(s) trace σ`. Its zero integral forces the trace to vanish wherever `f > 0`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Weak equilibrium with zero body force, tested against compactly supported
global C¹ fields. Integrability is included so that the integral is meaningful. -/
def SatisfiesCompactEquilibrium (Ω : Set Vec3) (σ : Vec3 → Mat3) : Prop :=
  ∀ v : Vec3 → Vec3, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Ω →
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) Ω volume ∧
    (∫ x in Ω, frobInner (gradVec v x) (σ x)) = 0

/-- Weak formulation of zero body force and zero traction on `Γ`. Tests may
meet the boundary only in `Γ`. This formulation also makes sense for a traction
given by a distribution. -/
def SatisfiesFreePatchEquilibrium (Ω Γ : Set Vec3) (σ : Vec3 → Mat3) : Prop :=
  ∀ v : Vec3 → Vec3, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ∩ frontier Ω ⊆ Γ →
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) Ω volume ∧
    (∫ x in Ω, frobInner (gradVec v x) (σ x)) = 0

private lemma integrableOn_stress_test {Ω : Set Vec3} {σ : Vec3 → Mat3}
    (hInt : ∀ i j, IntegrableOn (fun x => σ x i j) Ω volume)
    {v : Vec3 → Vec3} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) Ω volume := by
  unfold IntegrableOn frobInner
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hd : ContDiff ℝ 1 (fun x => v x i) := (contDiff_coord i).comp hv
  have hg : Continuous (fun x => gradVec v x i j) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
      (hd.continuous_fderiv one_ne_zero)
  have hi : HasCompactSupport (fun x => v x i) :=
    hc.comp_left (g := fun z : Vec3 => z i) rfl
  have hs : HasCompactSupport (fun x => gradVec v x i j) :=
    hi.fderiv_apply ℝ (Pi.single j 1)
  exact (Integrable.locallyIntegrable (hInt i j)).integrable_smul_left_of_hasCompactSupport hg hs

/-- Gauss–Green implies the weak formulation when the boundary measure is
carried on the frontier and the traction density vanishes a.e. on the patch. -/
theorem freePatchEquilibrium_of_gaussGreen
    {Ω Γ : Set Vec3} {μBdy : Measure Vec3} {σ : Vec3 → Mat3} {divσ t : Vec3 → Vec3}
    (hBdy : ∀ᵐ x ∂μBdy, x ∈ frontier Ω)
    (hFree : ∀ᵐ x ∂μBdy.restrict Γ, t x = 0)
    (hInt : ∀ i j, IntegrableOn (fun x => σ x i j) Ω volume)
    (hdiv : ∀ᵐ x ∂volume.restrict Ω, divσ x = 0)
    (hGG : SatisfiesGaussGreen Ω μBdy σ divσ t) :
    SatisfiesFreePatchEquilibrium Ω Γ σ := by
  intro v hv hc hs
  have hzero : (fun x => dotProduct (v x) (divσ x)) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hdiv] with x hx
    simp [hx]
  have hΓ := (ae_restrict_iff' ((isClosed_tsupport v).inter isClosed_frontier).measurableSet).mp
    (ae_restrict_of_ae_restrict_of_subset hs hFree)
  have hbd : (fun x => dotProduct (v x) (t x)) =ᵐ[μBdy] 0 := by
    filter_upwards [hBdy, hΓ] with x hx ht
    by_cases hxs : x ∈ tsupport v
    · simp [ht ⟨hxs, hx⟩]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hint := integrableOn_stress_test hInt hv hc
  have hbal := hGG univ v isOpen_univ (subset_univ _) hv.contDiffOn
    ((integrable_zero _ _ _).congr hzero.symm) hint ((integrable_zero _ _ _).congr hbd.symm)
  rw [integral_congr_ae hzero, integral_congr_ae hbd] at hbal
  simp only [Pi.zero_apply, integral_zero, zero_add] at hbal
  exact ⟨hint, hbal⟩

/-- The zero extension remains weakly equilibrated across the free patch. -/
theorem compactEquilibrium_zero_extension
    {Ω V Γ : Set Vec3} {σ : Vec3 → Mat3}
    (hΩ : IsOpen Ω) (hpatch : V ∩ frontier Ω ⊆ Γ)
    (heq : SatisfiesFreePatchEquilibrium Ω Γ σ) :
    SatisfiesCompactEquilibrium (Ω ∪ V) (Ω.indicator σ) := by
  intro v hv hc hs
  have htest : (fun x => frobInner (gradVec v x) (Ω.indicator σ x)) =
      Ω.indicator (fun x => frobInner (gradVec v x) (σ x)) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx, frobInner]
  rw [htest, integrableOn_indicator_iff hΩ.measurableSet.nullMeasurableSet,
    setIntegral_indicator hΩ.measurableSet, inter_eq_self_of_subset_left subset_union_left,
    inter_eq_self_of_subset_right subset_union_left]
  apply heq v hv hc
  rintro x ⟨hx, hxb⟩
  have hxΩ : x ∉ Ω := by
    rw [← hΩ.interior_eq]
    exact hxb.2
  exact hpatch ⟨(hs hx).resolve_left hxΩ, hxb⟩

/-- The cohesionless cone is preserved by extension by zero. -/
theorem mc_zero_extension {Ω : Set Vec3} {σ : Vec3 → Mat3} {φ : ℝ}
    (hΩ : MeasurableSet Ω) (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) :
    ∀ᵐ x ∂volume, InMohrCoulombZero φ (Ω.indicator σ x) := by
  filter_upwards [(ae_restrict_iff' hΩ).mp hMC] with x hx
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h]
    exact hx h
  rw [indicator_of_notMem h]
  have hz : (0 : Mat3).IsHermitian := Matrix.isHermitian_zero
  refine ⟨hz, ?_⟩
  simp [hz.eigenvalues_eq_zero_iff.mpr rfl]

/-! ## A radial test on a closed ball -/

private lemma radiusSq_contDiff (c : Vec3) :
    ContDiff ℝ 1 (fun x : Vec3 => vec3NormSq (x - c)) := by
  simp only [vec3NormSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  fun_prop

private lemma radiusSq_derivative (c x : Vec3) :
    ∃ L : Vec3 →L[ℝ] ℝ, HasFDerivAt (fun y => vec3NormSq (y - c)) L x ∧
      ∀ j, L (Pi.single j 1) = 2 * (x - c) j := by
  let p := fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)
  let L := ∑ i : Fin 3, ((x i - c i) • p i + (x i - c i) • p i)
  refine ⟨L, ?_, ?_⟩
  · have h : ∀ i : Fin 3, HasFDerivAt (fun y => y i - c i) (p i) x :=
      fun i => (hasFDerivAt_coord i x).sub_const (c i)
    have hd := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (h i).mul (h i))
    rw [show (fun y => vec3NormSq (y - c)) = ∑ i : Fin 3,
      (fun y : Vec3 => y i - c i) * (fun y => y i - c i) by
        ext y
        simp [vec3NormSq, dotProduct]]
    exact hd
  · intro j
    simp [L, p, Pi.single_apply, Finset.sum_add_distrib, two_mul]

/-- A smooth profile, positive for squared radii below `R²` and flat at the
cutoff. The exponential enforces the desired logarithmic slope. -/
private def radialWeight (k R s : ℝ) : ℝ :=
  Real.exp (-k * s) * expNegInvGlue (R ^ 2 - s)

private lemma radialWeight_contDiff (k R : ℝ) : ContDiff ℝ 1 (radialWeight k R) := by
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    (hg.comp (contDiff_const.sub contDiff_id))

private lemma radialWeight_slope (k R s : ℝ) :
    deriv (radialWeight k R) s ≤ -k * radialWeight k R s := by
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  have hcut : HasDerivAt (fun t => expNegInvGlue (R ^ 2 - t))
      (deriv expNegInvGlue (R ^ 2 - s) * (0 - 1)) s :=
    (hg.differentiable one_ne_zero _).hasDerivAt.comp s
      ((hasDerivAt_const s (R ^ 2)).sub (hasDerivAt_id' s))
  have hexp : HasDerivAt (fun t => Real.exp (-k * t)) (Real.exp (-k * s) * (-k * 1)) s :=
    ((hasDerivAt_id' s).const_mul (-k)).exp
  have hd := (hexp.mul hcut).deriv
  change deriv (radialWeight k R) s = _ at hd
  rw [hd]
  have hn : 0 ≤ deriv expNegInvGlue (R ^ 2 - s) := expNegInvGlue.monotone.deriv_nonneg
  unfold radialWeight
  linarith only [mul_nonneg (Real.exp_pos (-k * s)).le hn]

private def radialTest (c : Vec3) (k R : ℝ) (x : Vec3) : Vec3 :=
  radialWeight k R (vec3NormSq (x - c)) • (x - c)

private lemma radialTest_contDiff (c : Vec3) (k R : ℝ) :
    ContDiff ℝ 1 (radialTest c k R) :=
  ((radialWeight_contDiff k R).comp (radiusSq_contDiff c)).smul
    (contDiff_id.sub contDiff_const)

private lemma radialTest_support (c : Vec3) (k R : ℝ) :
    tsupport (radialTest c k R) ⊆ closedBall3 c R := by
  refine closure_minimal ?_ (isClosed_le (radiusSq_contDiff c).continuous continuous_const)
  intro x hx
  change vec3NormSq (x - c) ≤ R ^ 2
  by_contra! h
  exact hx (by simp [radialTest, radialWeight, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le)])

private lemma radialTest_compact (c : Vec3) (k R : ℝ) (hR : 0 < R) :
    HasCompactSupport (radialTest c k R) := by
  refine (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  have h : vec3NormSq (x - c) ≤ R ^ 2 := radialTest_support c k R hx
  rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
  intro i
  rw [Real.dist_eq, abs_le]
  have hi : (x i - c i) ^ 2 ≤ vec3NormSq (x - c) := by
    simp only [vec3NormSq, dotProduct, Pi.sub_apply, ← sq]
    exact Finset.single_le_sum (f := fun j => (x j - c j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  constructor <;> nlinarith only [hi, h, hR]

private lemma radialTest_pairing (c x : Vec3) (k R : ℝ) (A : Mat3) :
    frobInner (gradVec (radialTest c k R) x) A =
      radialWeight k R (vec3NormSq (x - c)) * A.trace +
        2 * deriv (radialWeight k R) (vec3NormSq (x - c)) * normalStress A (x - c) := by
  obtain ⟨L, hL, hLj⟩ := radiusSq_derivative c x
  have hf := ((radialWeight_contDiff k R).differentiable one_ne_zero
    (vec3NormSq (x - c))).hasDerivAt.comp_hasFDerivAt x hL
  have hg (i j : Fin 3) : gradVec (radialTest c k R) x i j =
      radialWeight k R (vec3NormSq (x - c)) * (1 : Mat3) i j +
        2 * deriv (radialWeight k R) (vec3NormSq (x - c)) * (x - c) i * (x - c) j := by
    have hd := hf.mul ((hasFDerivAt_coord i x).sub_const (c i))
    change HasFDerivAt (fun y => radialTest c k R y i) _ x at hd
    unfold gradVec
    rw [hd.fderiv]
    simp [hLj, Pi.single_apply, Matrix.one_apply]
    ring
  simp only [frobInner, hg, normalStress, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_three, Matrix.one_apply]
  simp
  ring

private lemma trace_le_radial_stress {φ r : ℝ} {A : Mat3} {d : Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hA : InMohrCoulombZero φ A)
    (hr : 0 < r) (hd : r ^ 2 ≤ vec3NormSq d) :
    A.trace ≤ ((2 * K_p φ + 1) / r ^ 2) * normalStress A d := by
  have hs : 0 < vec3NormSq d := lt_of_lt_of_le (sq_pos_of_pos hr) hd
  have hn : vec3NormSq ((vec3Norm d)⁻¹ • d) = 1 := by
    unfold vec3NormSq
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, vec3Norm_sq]
    exact inv_mul_cancel₀ hs.ne'
  have hscale : normalStress A ((vec3Norm d)⁻¹ • d) =
      (vec3NormSq d)⁻¹ * normalStress A d := by
    unfold normalStress
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, vec3Norm_sq]
  have htr := mc_trace_le_mul_normalStress hφ hA hn
  rw [hscale, mul_left_comm, inv_mul_eq_div, le_div_iff₀ hs] at htr
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
  exact (mul_le_mul_of_nonneg_left hd (mc_trace_nonneg hA)).trans htr

/-- Outside the empty core the radial derivative more than compensates for the
trace term. The same estimate holds inside the core because the stress is zero. -/
private lemma radialTest_estimate {φ r : ℝ} {A : Mat3} {c x : Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hA : InMohrCoulombZero φ A) (hr : 0 < r)
    (hcore : x ∈ openBall3 c r → A = 0) (R : ℝ) :
    let k := (2 * K_p φ + 1) / r ^ 2
    frobInner (gradVec (radialTest c k R) x) A ≤
      -(radialWeight k R (vec3NormSq (x - c)) * A.trace) := by
  intro k
  by_cases hx : x ∈ openBall3 c r
  · simp [hcore hx, frobInner]
  have htr : A.trace ≤ k * normalStress A (x - c) :=
    trace_le_radial_stress hφ hA hr (le_of_not_gt hx)
  have hk : 0 < k := div_pos (by linarith [K_p_pos hφ]) (sq_pos_of_pos hr)
  have hq := nonneg_of_mul_nonneg_right ((mc_trace_nonneg hA).trans htr) hk
  have hw : 0 ≤ radialWeight k R (vec3NormSq (x - c)) :=
    mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)
  rw [radialTest_pairing]
  linarith only [mul_le_mul_of_nonneg_left htr hw,
    mul_le_mul_of_nonneg_right (radialWeight_slope k R (vec3NormSq (x - c))) hq]

/-- Propagation between concentric balls by a single compactly supported test.
There is no regularity requirement on the stress beyond weak equilibrium and
almost everywhere membership in the cone. -/
theorem ball_zero_of_compactEquilibrium
    {Ω : Set Vec3} {σ : Vec3 → Mat3} {φ : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (heq : SatisfiesCompactEquilibrium Ω σ)
    {c : Vec3} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hsub : closedBall3 c R ⊆ Ω)
    (hzero : ∀ᵐ x ∂volume.restrict (openBall3 c r), σ x = 0) :
    ∀ᵐ x ∂volume.restrict (openBall3 c R), σ x = 0 := by
  let k := (2 * K_p φ + 1) / r ^ 2
  let v := radialTest c k R
  let g := fun x => frobInner (gradVec v x) (σ x)
  obtain ⟨hint, hbal⟩ := heq v (radialTest_contDiff c k R) (radialTest_compact c k R hR)
    ((radialTest_support c k R).trans hsub)
  have hcore := (ae_restrict_iff' (isOpen_openBall3 c r).measurableSet).mp hzero
  have hbound : ∀ᵐ x ∂volume.restrict Ω,
      g x ≤ -(radialWeight k R (vec3NormSq (x - c)) * (σ x).trace) := by
    filter_upwards [hMC, ae_restrict_of_ae hcore] with x hx hz
    exact radialTest_estimate hφ hx hr hz R
  have hnonpos : g ≤ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hbound, hMC] with x h hx
    exact h.trans (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)) (mc_trace_nonneg hx)))
  have hg : g =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_iff_of_ae_le hint (integrable_zero _ _ _) hnonpos).mp (by simpa using hbal)
  have hsub' : openBall3 c R ⊆ Ω := openBall3_subset_closedBall3.trans hsub
  filter_upwards [ae_restrict_mem (isOpen_openBall3 c R).measurableSet,
    ae_restrict_of_ae_restrict_of_subset hsub' hMC,
    ae_restrict_of_ae_restrict_of_subset hsub' hbound,
    ae_restrict_of_ae_restrict_of_subset hsub' hg] with x hx hm hb hz
  have hw : 0 < radialWeight k R (vec3NormSq (x - c)) :=
    mul_pos (Real.exp_pos _) (expNegInvGlue.pos_of_pos (sub_pos.mpr hx))
  apply mc_eq_zero_of_trace_eq_zero hm
  refine le_antisymm (le_of_not_gt fun h => ?_) (mc_trace_nonneg hm)
  change g x = 0 at hz
  rw [hz] at hb
  exact (neg_neg_of_pos (mul_pos hw h)).not_ge hb

/-! ## Propagation on a connected open set -/

private lemma centered_mem_openBall3 (x : Vec3) {r : ℝ} (hr : 0 < r) :
    x ∈ openBall3 x r := by
  simp [openBall3, vec3NormSq, dotProduct]
  positivity

private lemma nearby_closedBall3 {x y : Vec3} {R : ℝ} (hx : x ∈ openBall3 y (R / 2)) :
    closedBall3 x (R / 2) ⊆ closedBall3 y R := by
  intro z hz
  have hsum : vec3NormSq (z - y) + vec3NormSq ((z - x) - (x - y)) =
      2 * (vec3NormSq (z - x) + vec3NormSq (x - y)) := by
    simp only [vec3NormSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  change vec3NormSq (x - y) < (R / 2) ^ 2 at hx
  change vec3NormSq (z - x) ≤ (R / 2) ^ 2 at hz
  change vec3NormSq (z - y) ≤ R ^ 2
  linarith only [hx, hz, hsum, vec3NormSq_nonneg ((z - x) - (x - y))]

/-- On a connected open set a weakly equilibrated cohesionless stress vanishes
a.e. as soon as it vanishes a.e. on a nonempty open subset. -/
theorem theorem_2B_no_self_locking_of_compactEquilibrium
    {Ω U : Set Vec3} {σ : Vec3 → Mat3} {φ : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (heq : SatisfiesCompactEquilibrium Ω σ)
    (hU : IsOpen U) (hne : (Ω ∩ U).Nonempty)
    (hzero : ∀ᵐ x ∂volume.restrict U, σ x = 0) :
    ∀ᵐ x ∂volume.restrict Ω, σ x = 0 := by
  let ι := {V : Set Vec3 // IsOpen V ∧ ∀ᵐ x ∂volume.restrict V, σ x = 0}
  let B : ι → Set Vec3 := fun V => V.val
  let S := ⋃ V, B V
  have ho (V : ι) : IsOpen (B V) := V.property.1
  have hS : IsOpen S := isOpen_iUnion ho
  have hUS : U ⊆ S := subset_iUnion B (⟨U, hU, hzero⟩ : ι)
  -- A countable subcover keeps the union of the local exceptional sets null.
  have hzeroS : ∀ᵐ x ∂volume.restrict S, σ x = 0 := by
    obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable B ho
    rw [show S = ⋃ V ∈ T, B V from hcover.symm, ae_restrict_biUnion_iff _ hT]
    exact fun V _ => V.property.2
  have hsub : Ω ⊆ S := by
    apply hconn.subset_of_closure_inter_subset hS (hne.mono (inter_subset_inter_right _ hUS))
    rintro y ⟨hy, hyΩ⟩
    obtain ⟨R, hR, hball⟩ := closedBall3_subset_of_isOpen hΩ hyΩ
    have hhalf := half_pos hR
    obtain ⟨x, hx, hxS⟩ := mem_closure_iff.mp hy _ (isOpen_openBall3 y (R / 2))
      (centered_mem_openBall3 y hhalf)
    obtain ⟨r, hr, hsmall⟩ := closedBall3_subset_of_isOpen hS hxS
    have hz := ball_zero_of_compactEquilibrium hφ hMC heq hr hhalf
      ((nearby_closedBall3 hx).trans hball)
      (ae_restrict_of_ae_restrict_of_subset (openBall3_subset_closedBall3.trans hsmall) hzeroS)
    have hyx : y ∈ openBall3 x (R / 2) := by
      have hsymm : vec3NormSq (y - x) = vec3NormSq (x - y) := by
        simp only [vec3NormSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
        ring
      change vec3NormSq (y - x) < (R / 2) ^ 2
      rw [hsymm]
      exact hx
    exact mem_iUnion.mpr ⟨⟨openBall3 x (R / 2), isOpen_openBall3 _ _, hz⟩, hyx⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub hzeroS

/-! ## Passage through the traction-free patch -/

/-- Weak form of Theorem 2B. The only exterior geometry needed is one patch
point approached from outside the closure. The relative openness of the patch
is expressed as intersection with an open set in the ambient space. -/
theorem theorem_2B_no_self_locking_of_weak_free_patch
    {Ω Γ : Set Vec3} {σ : Vec3 → Mat3} {φ : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hΓ : ∃ W : Set Vec3, IsOpen W ∧ Γ = W ∩ frontier Ω)
    (hext : ∃ p ∈ Γ, p ∈ closure (closure Ω)ᶜ)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (heq : SatisfiesFreePatchEquilibrium Ω Γ σ) :
    ∀ᵐ x ∂volume.restrict Ω, σ x = 0 := by
  obtain ⟨W, hW, rfl⟩ := hΓ
  obtain ⟨p, ⟨hpW, hpb⟩, hpout⟩ := hext
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW p hpW
  let V := Metric.ball p r
  have hV : IsOpen V := Metric.isOpen_ball
  have hpV : p ∈ V := Metric.mem_ball_self hr
  have hin : (Ω ∩ V).Nonempty :=
    (mem_closure_iff.mp hpb.1 V hV hpV).mono (inter_comm V Ω).subset
  have hconn' : IsPreconnected (Ω ∪ V) := hconn.union' hin Metric.isPreconnected_ball
  have hMC' : ∀ᵐ x ∂volume.restrict (Ω ∪ V), InMohrCoulombZero φ (Ω.indicator σ x) :=
    ae_restrict_of_ae (mc_zero_extension hΩ.measurableSet hMC)
  have heq' : SatisfiesCompactEquilibrium (Ω ∪ V) (Ω.indicator σ) :=
    compactEquilibrium_zero_extension hΩ (inter_subset_inter_left _ hsub) heq
  let U := V ∩ (closure Ω)ᶜ
  have hU : IsOpen U := hV.inter isClosed_closure.isOpen_compl
  have hne : ((Ω ∪ V) ∩ U).Nonempty := by
    obtain ⟨x, hxV, hxout⟩ := mem_closure_iff.mp hpout V hV hpV
    exact ⟨x, Or.inr hxV, hxV, hxout⟩
  have hzero : ∀ᵐ x ∂volume.restrict U, Ω.indicator σ x = 0 :=
    ae_restrict_of_forall_mem hU.measurableSet fun _ hx =>
      indicator_of_notMem (fun h => hx.2 (subset_closure h)) _
  have hz := theorem_2B_no_self_locking_of_compactEquilibrium hφ (hΩ.union hV)
    hconn' hMC' heq' hU hne hzero
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    ae_restrict_of_ae_restrict_of_subset subset_union_left hz] with x hx h
  rwa [indicator_of_mem hx] at h

/-- **Theorem 2B, absence of unloaded self-locking.** A cohesionless field with
zero body force and zero traction on a nonempty relatively open boundary patch
vanishes a.e. on the original connected domain. The regular-open identity
`interior (closure Ω) = Ω` supplies the exterior geometry of a Lipschitz domain.
Only integrability of the entries and the stated Gauss–Green identity are needed
for the balance law. No friction or traction condition is imposed elsewhere. -/
theorem theorem_2B_no_self_locking_of_free_patch
    {Ω Γ : Set Vec3} {μBdy : Measure Vec3} {σ : Vec3 → Mat3} {divσ t : Vec3 → Vec3} {φ : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hreg : interior (closure Ω) = Ω) (hconn : IsPreconnected Ω)
    (hΓ : ∃ W : Set Vec3, IsOpen W ∧ Γ = W ∩ frontier Ω) (hne : Γ.Nonempty)
    (hBdy : ∀ᵐ x ∂μBdy, x ∈ frontier Ω)
    (hFree : ∀ᵐ x ∂μBdy.restrict Γ, t x = 0)
    (hInt : ∀ i j, IntegrableOn (fun x => σ x i j) Ω volume)
    (hdiv : ∀ᵐ x ∂volume.restrict Ω, divσ x = 0)
    (hGG : SatisfiesGaussGreen Ω μBdy σ divσ t)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x)) :
    ∀ᵐ x ∂volume.restrict Ω, σ x = 0 := by
  have hΩ : IsOpen Ω := hreg ▸ isOpen_interior
  apply theorem_2B_no_self_locking_of_weak_free_patch hφ hΩ hconn hΓ _ hMC
    (freePatchEquilibrium_of_gaussGreen hBdy hFree hInt hdiv hGG)
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, hp, ?_⟩
  obtain ⟨W, _, rfl⟩ := hΓ
  rw [closure_compl, hreg, ← hΩ.interior_eq]
  exact hp.2.2

end GranularArching
