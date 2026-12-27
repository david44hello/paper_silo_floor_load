-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.ConeTrace

/-! # Integrability for a bounded body with a weak normal trace -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- A single compact set carries both interior volume and exterior area.
The data in the weak balance are componentwise L¹. -/
structure Body (Ω : Set Vec3) (μ : Measure Vec3) (σ : Vec3 → Mat3)
    (b t : Vec3 → Vec3) : Prop where
  finite : IsFiniteMeasure μ
  compact : ∃ K : Set Vec3, IsCompact K ∧ (∀ᵐ x ∂volume.restrict Ω, x ∈ K) ∧
    (∀ᵐ x ∂μ, x ∈ K)
  stress : ∀ i j, IntegrableOn (fun x => σ x i j) Ω volume
  force : ∀ i, IntegrableOn (fun x => b x i) Ω volume
  traction : ∀ i, Integrable (fun x => t x i) μ
  gg : SatisfiesGaussGreen Ω μ σ b t

variable {Ω : Set Vec3} {μ : Measure Vec3} {σ : Vec3 → Mat3}
    {b t : Vec3 → Vec3}

theorem integrable_of_compact_weight {ν : Measure Vec3} {K : Set Vec3}
    (hc : IsCompact K) (hs : ∀ᵐ x ∂ν, x ∈ K)
    {f g : Vec3 → ℝ} (hf : Continuous f) (hg : Integrable g ν) :
    Integrable (fun x => f x * g x) ν := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact hg.bdd_mul hf.aestronglyMeasurable (c := M) (hs.mono hM)

theorem Body.volume_mul (h : Body Ω μ σ b t)
    {f g : Vec3 → ℝ} (hf : Continuous f) (hg : IntegrableOn g Ω volume) :
    IntegrableOn (fun x => f x * g x) Ω volume := by
  obtain ⟨_,hc,hs,_⟩ := h.compact
  exact integrable_of_compact_weight hc hs hf hg

theorem Body.boundary_mul (h : Body Ω μ σ b t)
    {f g : Vec3 → ℝ} (hf : Continuous f) (hg : Integrable g μ) :
    Integrable (fun x => f x * g x) μ := by
  obtain ⟨_,hc,_,hs⟩ := h.compact
  exact integrable_of_compact_weight hc hs hf hg

theorem Body.tests (h : Body Ω μ σ b t) : TestIntegrals Ω μ σ b t := by
  intro v hv
  have hv' (i : Fin 3) : ContDiff ℝ 1 (fun x => v x i) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact integrable_finsetSum Finset.univ fun i _ =>
      h.volume_mul (hv' i).continuous (h.force i)
  · exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        h.volume_mul (((hv' i).continuous_fderiv one_ne_zero).clm_apply
          (continuous_const (y := (Pi.single j 1 : Vec3)))) (h.stress i j)
  · exact integrable_finsetSum Finset.univ fun i _ =>
      h.boundary_mul (hv' i).continuous (h.traction i)

/-- All continuous scalar weights are integrable on the bounded volume. -/
theorem Body.integrable (h : Body Ω μ σ b t)
    {f : Vec3 → ℝ} (hf : Continuous f) : IntegrableOn f Ω volume := by
  obtain ⟨K,hc,hs,_⟩ := h.compact
  have hfin : volume.restrict Ω K ≠ ⊤ :=
    ne_of_lt ((Measure.restrict_le_self (μ := volume) (s := Ω) K).trans_lt hc.measure_lt_top)
  have h1 : Integrable (fun _ => (1 : ℝ)) (volume.restrict Ω) := by
    rw [integrable_const_iff]
    right
    constructor
    rw [← measure_congr (show K =ᵐ[volume.restrict Ω] univ from by
      filter_upwards [hs] with x hx using iff_of_true hx (mem_univ x))]
    exact lt_top_iff_ne_top.mpr hfin
  simpa [IntegrableOn] using integrable_of_compact_weight hc hs hf h1

/-- Pull a continuous weight against a traction component back onto a horizontal face. -/
theorem Body.flat_integrable (h : Body Ω μ σ b t)
    {D : Set Vec2} {H : ℝ} (hface : siloBotMeasure D H ≤ μ) (i : Fin 3)
    {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn (fun p => f p * t (mkVec3 p H) i) D volume := by
  have hi := (h.boundary_mul (show Continuous (fun x => f (horiz x)) from
    hf.comp (by unfold horiz; fun_prop)) (h.traction i)).mono_measure hface
  have he : ∀ p, horiz (mkVec3 p H) = p := fun p => by
    ext j; fin_cases j <;> rfl
  simpa only [IntegrableOn, Function.comp_def, he] using hi.comp_measurable (measurable_mkVec3_const H)


theorem Body.flat_vertical (h : Body Ω μ σ b t)
    {D : Set Vec2} {H : ℝ} (hface : siloBotMeasure D H ≤ μ) :
    IntegrableOn (fun p => t (mkVec3 p H) 2) D volume := by
  simpa using h.flat_integrable hface 2 (continuous_const (y := (1 : ℝ)))

theorem Body.flat_moment (h : Body Ω μ σ b t)
    {D : Set Vec2} {H : ℝ} (hface : siloBotMeasure D H ≤ μ) :
    IntegrableOn (fun p => dotProduct p (horiz (t (mkVec3 p H)))) D volume := by
  simp [dotProduct, horiz, Fin.sum_univ_two]
  exact (h.flat_integrable hface 0 (continuous_apply 0)).add
    (h.flat_integrable hface 1 (continuous_apply 1))

end GranularArching
