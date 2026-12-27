-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.BoundaryTrace
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing a weak traction on a supporting level set

The weight exp(k s) selects the zero set of a nonpositive function s.
Inside the body its derivative is a nonnegative multiple of the normal.
This avoids a surface change of variables in the thin layer.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

private theorem exp_level_limit {μ : Measure Vec3} {s f : Vec3 → ℝ}
    (hs : Continuous s) (hs' : ∀ᵐ x ∂μ, s x ≤ 0) (hf : Integrable f μ) :
    Tendsto (fun k : ℕ => ∫ x, Real.exp (k * s x) * f x ∂μ) atTop
      (𝓝 (∫ x in {x | s x = 0}, f x ∂μ)) := by
  rw [← integral_indicator (isClosed_eq hs continuous_const).measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun k => (show Continuous (fun x => Real.exp (k * s x)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hf.norm ?_ ?_
  · intro k
    filter_upwards [hs'] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx))
  · filter_upwards [hs'] with x hx
    by_cases h : s x = 0
    · simp [h]
    · rw [indicator_of_notMem (show x ∉ {x | s x = 0} from h)]
      simp_rw [Real.exp_natCast_mul]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (s x)).le
        (Real.exp_lt_one_iff.mpr (lt_of_le_of_ne hx h))).mul_const (f x)

/-- On a finite Borel measure, nonnegative smooth tests detect the sign of an L¹ density. -/
theorem trace_ae_nonneg {μ : Measure Vec3} [IsFiniteMeasure μ] {f : Vec3 → ℝ}
    (hf : Integrable f μ)
    (ht : ∀ ψ : Vec3 → ℝ, ContDiff ℝ 1 ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, ψ x * f x ∂μ) : ∀ᵐ x ∂μ, 0 ≤ f x := by
  let g := hf.aemeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aemeasurable.ae_eq_mk
  suffices h : ∀ᵐ x ∂μ, 0 ≤ g x by
    filter_upwards [h, hfg] with x hx he using he.symm ▸ hx
  rw [ae_iff]
  simp only [not_le]
  by_contra h
  obtain ⟨K, hK, hc, hp⟩ :=
    (measurableSet_lt (show Measurable g from hf.aemeasurable.measurable_mk)
      (measurable_const (a := (0 : ℝ)))).exists_lt_isClosed_of_ne_top
      (measure_ne_top μ _) (pos_iff_ne_zero.mpr h)
  obtain ⟨u, hu, hd, hr⟩ := hc.isOpen_compl.exists_contDiff_support_eq (n := 1)
  have hu0 : ∀ x, 0 ≤ u x := fun x => (hr (mem_range_self x)).1
  have he : {x | -u x = 0} = K := by
    ext x
    change -u x = 0 ↔ x ∈ K
    rw [neg_eq_zero, ← Function.notMem_support, hu, mem_compl_iff, not_not]
  have hlim := exp_level_limit hd.continuous.neg (ae_of_all μ fun x => neg_nonpos.mpr (hu0 x)) hf
  change Tendsto _ _ (𝓝 (∫ x in {x | -u x = 0}, f x ∂μ)) at hlim
  rw [he] at hlim
  have hpos : 0 ≤ ∫ x in K, f x ∂μ :=
    ge_of_tendsto hlim (Eventually.of_forall fun k =>
      ht _ (by change ContDiff ℝ 1 (fun x => Real.exp ((k : ℝ) * -u x)); fun_prop)
        (fun _ => (Real.exp_pos _).le))
  have hgpos : 0 ≤ᵐ[μ.restrict K] (fun x => -g x) := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx using
      neg_nonneg.mpr (le_of_lt (hK hx))
  have hsub : K ⊆ Function.support (fun x => -g x) ∩ K :=
    fun x hx => ⟨neg_ne_zero.mpr (ne_of_lt (hK hx)), hx⟩
  have hneg := (setIntegral_pos_iff_support_of_nonneg_ae hgpos
    (hf.congr hfg).neg.integrableOn).mpr (hp.trans_le (measure_mono hsub))
  rw [integral_neg, ← integral_congr_ae (ae_restrict_of_ae hfg)] at hneg
  linarith


/-- Integrability for smooth tests, separated from the weak balance law. -/
def TestIntegrals (Ω : Set Vec3) (μ : Measure Vec3) (σ : Vec3 → Mat3)
    (b t : Vec3 → Vec3) : Prop :=
  ∀ v : Vec3 → Vec3, ContDiff ℝ 1 v →
    IntegrableOn (fun x => dotProduct (v x) (b x)) Ω volume ∧
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) Ω volume ∧
    Integrable (fun x => dotProduct (v x) (t x)) μ

/-- Coordinate gradient in the Euclidean pairing. -/
def levelGrad (s : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun j => fderiv ℝ s x (Pi.single j 1)

private theorem exp_test_gradient {s : Vec3 → ℝ} {v : Vec3 → Vec3} (k : ℕ)
    (hs : ContDiff ℝ 1 s) (hv : ContDiff ℝ 1 v) (x : Vec3) (A : Mat3) :
    frobInner (gradVec (fun y => Real.exp (k * s y) • v y) x) A =
      Real.exp (k * s x) * frobInner (gradVec v x) A +
      Real.exp (k * s x) * k * dotProduct (v x) (A.mulVec (levelGrad s x)) := by
  have hcoord (i j : Fin 3) :
      gradVec (fun y => Real.exp (k * s y) • v y) x i j =
        Real.exp (k * s x) * gradVec v x i j +
        Real.exp (k * s x) * k * v x i * levelGrad s x j := by
    have hvi : ContDiff ℝ 1 (fun y => v y i) := by fun_prop
    have h1 := ((hs.differentiable one_ne_zero x).hasFDerivAt.const_mul (k : ℝ)).exp
    have h2 := h1.mul (hvi.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ ((fun y => Real.exp (k * s y)) * (fun y => v y i)) x (Pi.single j 1) = _
    rw [h2.fderiv]
    change Real.exp (k * s x) * gradVec v x i j +
      v x i * (Real.exp (k * s x) * (k * levelGrad s x j)) = _
    ring
  simp only [frobInner, hcoord, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The weak normal trace pairs nonnegatively with any smooth test whose contraction
with the normal flux is nonnegative throughout the body. -/
theorem trace_level_integral {Ω : Set Vec3} {μ : Measure Vec3} {σ : Vec3 → Mat3}
    {b t : Vec3 → Vec3} {s : Vec3 → ℝ} {v : Vec3 → Vec3}
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hs : ContDiff ℝ 1 s) (hsΩ : ∀ᵐ x ∂volume.restrict Ω, s x < 0)
    (hsμ : ∀ᵐ x ∂μ, s x ≤ 0) (hv : ContDiff ℝ 1 v)
    (hflux : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ dotProduct (v x) ((σ x).mulVec (levelGrad s x))) :
    0 ≤ ∫ x in {x | s x = 0}, dotProduct (v x) (t x) ∂μ := by
  obtain ⟨h1,h2,h3⟩ := hI v hv
  have hs0 := hsΩ.mono fun _ hx => hx.le
  have hlim := (exp_level_limit hs.continuous hs0 h1).add (exp_level_limit hs.continuous hs0 h2)
  have hzero : (volume.restrict Ω) {x | s x = 0} = 0 := by
    exact measure_mono_null (fun x hx => not_lt.mpr (le_of_eq (Eq.symm hx))) (ae_iff.mp hsΩ)
  simp only [setIntegral_measure_zero _ hzero, add_zero] at hlim
  apply le_of_tendsto_of_tendsto hlim (exp_level_limit hs.continuous hsμ h3)
  filter_upwards with k
  let w := fun x => Real.exp (k * s x) • v x
  have hw : ContDiff ℝ 1 w := by unfold w; fun_prop
  obtain ⟨hd,hg,ht⟩ := hI w hw
  have heq := hGG univ w isOpen_univ (subset_univ _) hw.contDiffOn hd hg ht
  simp only [w, smul_dotProduct, smul_eq_mul] at heq
  rw [← heq]
  apply add_le_add le_rfl
  have hi : IntegrableOn (fun x => Real.exp (k * s x) * frobInner (gradVec v x) (σ x))
      Ω volume := by
    refine h2.bdd_mul (show Continuous (fun x => Real.exp (k * s x)) by fun_prop).aestronglyMeasurable
      (c := 1) ?_
    filter_upwards [hsΩ] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx.le
  apply integral_mono_ae hi hg
  filter_upwards [hflux] with x hx
  dsimp only [w]
  rw [exp_test_gradient k hs hv]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hx)


/-- The testing argument on a patch. A smooth cutoff may be included in v. -/
theorem trace_level_nonneg {Ω : Set Vec3} {μ : Measure Vec3} [IsFiniteMeasure μ]
    {σ : Vec3 → Mat3} {b t : Vec3 → Vec3} {s : Vec3 → ℝ} {v : Vec3 → Vec3}
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hs : ContDiff ℝ 1 s) (hsΩ : ∀ᵐ x ∂volume.restrict Ω, s x < 0)
    (hsμ : ∀ᵐ x ∂μ, s x ≤ 0) (hv : ContDiff ℝ 1 v)
    (hflux : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ dotProduct (v x) ((σ x).mulVec (levelGrad s x))) :
    ∀ᵐ x ∂μ, s x = 0 → 0 ≤ dotProduct (v x) (t x) := by
  refine (ae_restrict_iff' (isClosed_eq hs.continuous continuous_const).measurableSet).mp ?_
  apply trace_ae_nonneg (hI v hv).2.2.integrableOn
  intro ψ hψ hp
  have h := trace_level_integral hGG hI hs hsΩ hsμ
    (v := fun x => ψ x • v x) (hψ.smul hv) (by
    filter_upwards [hflux] with x hx
    simpa only [smul_dotProduct, smul_eq_mul] using mul_nonneg (hp x) hx)
  simpa only [smul_dotProduct, smul_eq_mul] using h

end GranularArching
