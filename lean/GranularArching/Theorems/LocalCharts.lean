-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.ConeTrace
public import GranularArching.Theorems.SiloTrace
public import GranularArching.Theorems.Roof
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Local defining functions for weak boundary traction

Two nested cutoffs extend a defining function and its normal to global tests.
The inner cutoff is supported where the outer one is locally constant, so
the derivative of the interpolation never enters the normal condition.

The countable cover argument allows a different null set on each patch.
For a silo, planar data suffice for the whole lateral surface at every height.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter Metric

namespace GranularArching

variable {Ω : Set Vec3} {μ : Measure Vec3} {x : Vec3} {U : Set Vec3}
    {s : Vec3 → ℝ} {n : Vec3 → Vec3}

/-- Extend a local defining function and a local unit normal. The extension
equals the given data near the center and is constant off the patch. -/
theorem exists_supportingChart_of_local (hU : U ∈ 𝓝 x)
    (hs : ContDiffAt ℝ 1 s x) (hn : ContDiffAt ℝ 1 n x)
    (hi : ∀ᵐ y ∂volume.restrict Ω, y ∈ U → s y < 0)
    (ho : ∀ᵐ y ∂μ, y ∈ U → s y ≤ 0)
    (hu : ∀ y ∈ U, vec3NormSq (n y) = 1)
    (hg : ∀ᵐ y ∂volume.restrict Ω, y ∈ U → ∃ a : ℝ, 0 ≤ a ∧ levelGrad s y = a • n y) :
    ∃ C : SupportingChart Ω μ,
      (∀ᶠ y in 𝓝 x, C.s y = s y ∧ C.n y = n y ∧ C.w y = 1) ∧
      ∀ y ∉ U, C.s y = -1 ∧ C.n y = 0 ∧ C.w y = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ContDiffAt ℝ 1 s y ∧ ContDiffAt ℝ 1 n y :=
    (eventually_mem_set.mpr hU).and ((hs.eventually (by simp)).and (hn.eventually (by simp)))
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp hloc
  let f : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let w : ContDiffBump x := ⟨f.rIn / 2 / 2, f.rIn / 2,
    half_pos (half_pos f.rIn_pos), half_lt_self (half_pos f.rIn_pos)⟩
  let S := fun y => f y * s y + (f y - 1)
  let N := fun y => f y • n y
  have hzero (y : Vec3) (hy : y ∉ closedBall x r) : ∀ᶠ z in 𝓝 y, f z = 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
    exact f.zero_of_le_dist (le_of_not_ge (show ¬dist z x ≤ r from hz))
  have hS : ContDiff ℝ 1 S := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ closedBall x r
    · exact (f.contDiffAt.mul (hrU hy).2.1).add (f.contDiffAt.sub contDiffAt_const)
    · apply (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero y hy] with z hz
      simp [S, hz]
  have hN : ContDiff ℝ 1 N := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ closedBall x r
    · exact f.contDiffAt.smul (hrU hy).2.2
    · apply (contDiffAt_const (c := (0 : Vec3))).congr_of_eventuallyEq
      filter_upwards [hzero y hy] with z hz
      simp [N, hz]
  have hpos (y : Vec3) (hy : 0 < w y) : y ∈ U ∧ S =ᶠ[𝓝 y] s ∧ N y = n y := by
    have hb : y ∈ ball x f.rIn := by
      apply ball_subset_ball (half_lt_self f.rIn_pos).le
      change y ∈ ball x w.rOut
      rw [← w.support_eq]
      exact hy.ne'
    have hf := f.eventuallyEq_one_of_mem_ball hb
    refine ⟨(hrU (mem_closedBall.mpr ((mem_ball.mp hb).trans f.rIn_lt_rOut).le)).1, ?_, ?_⟩
    · filter_upwards [hf] with z hz
      simp [S, show f z = 1 from hz]
    · simp [N, show f y = 1 from hf.eq_of_nhds]
  have hneg : ∀ᵐ y ∂volume.restrict Ω, S y < 0 := by
    filter_upwards [hi] with y hy
    by_cases hb : y ∈ closedBall x r
    · rcases (f.nonneg' y).eq_or_lt with h | h
      · simp [S, ← h]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hy (hrU hb).1))
        (sub_nonpos.mpr f.le_one)
    · simp [S, (hzero y hb).self_of_nhds]
  have hle : ∀ᵐ y ∂μ, S y ≤ 0 := by
    filter_upwards [ho] with y hy
    by_cases hb : y ∈ closedBall x r
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos f.nonneg (hy (hrU hb).1))
        (sub_nonpos.mpr f.le_one)
    · simp [S, (hzero y hb).self_of_nhds]
  have hunit (y : Vec3) (hy : 0 < w y) : vec3NormSq (N y) = 1 := by
    rw [(hpos y hy).2.2]
    exact hu y (hpos y hy).1
  have hgrad : ∀ᵐ y ∂volume.restrict Ω, 0 < w y → ∃ a : ℝ, 0 ≤ a ∧ levelGrad S y = a • N y := by
    filter_upwards [hg] with y hy
    intro hw
    obtain ⟨hb, he, hn'⟩ := hpos y hw
    have hlevel : levelGrad S y = levelGrad s y := by
      unfold levelGrad
      rw [he.fderiv_eq]
    rw [hn', hlevel]
    exact hy hb
  refine ⟨⟨S, N, w, hS, hN, w.contDiff, w.nonneg', hneg, hle, hunit, hgrad⟩, ?_, ?_⟩
  · filter_upwards [f.eventuallyEq_one, w.eventuallyEq_one] with y hf hw
    simp [S, N, show f y = 1 from hf, show w y = 1 from hw]
  · intro y hy
    have hb : y ∉ closedBall x r := fun h => hy (hrU h).1
    have hw : w y = 0 := le_antisymm (le_of_not_gt fun h => hy (hpos y h).1) w.nonneg
    change S y = -1 ∧ N y = 0 ∧ w y = 0
    simp [S, N, (hzero y hb).self_of_nhds, hw]

/-- Euclidean unit normal pointing towards increasing values of the level function. -/
def levelNormal (s : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  (vec3Norm (levelGrad s x))⁻¹ • levelGrad s x

theorem contDiffAt_levelGrad (hs : ContDiffAt ℝ 2 s x) :
    ContDiffAt ℝ 1 (levelGrad s) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ s) x := hs.fderiv_right (by norm_num)
  exact contDiffAt_pi.mpr fun j => hd.clm_apply (contDiffAt_const (c := Pi.single j 1))

private theorem levelGrad_norm_pos (hg : levelGrad s x ≠ 0) : 0 < vec3Norm (levelGrad s x) :=
  Real.sqrt_pos_of_pos ((vec3NormSq_nonneg _).lt_of_ne' (mt dotProduct_self_eq_zero.mp hg))

theorem contDiffAt_levelNormal (hs : ContDiffAt ℝ 2 s x) (hg : levelGrad s x ≠ 0) :
    ContDiffAt ℝ 1 (levelNormal s) x := by
  have hd := contDiffAt_levelGrad hs
  have hsq : ContDiffAt ℝ 1 (fun y => vec3NormSq (levelGrad s y)) x := by
    simp only [vec3NormSq, dotProduct, Fin.sum_univ_three]
    fun_prop
  have hne : vec3NormSq (levelGrad s x) ≠ 0 := mt dotProduct_self_eq_zero.mp hg
  exact ((hsq.sqrt hne).inv (levelGrad_norm_pos hg).ne').smul hd

theorem levelNormal_unit (hg : levelGrad s x ≠ 0) : vec3NormSq (levelNormal s x) = 1 := by
  have h := (levelGrad_norm_pos hg).ne'
  unfold vec3NormSq levelNormal
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show dotProduct (levelGrad s x) (levelGrad s x) = _ from (vec3Norm_sq _).symm]
  field_simp

/-- A nonvanishing gradient at the center suffices. No prescribed extension
of the boundary normal or signed distance function is needed. -/
theorem exists_supportingChart_of_contDiffAt_two (hU : U ∈ 𝓝 x)
    (hs : ContDiffAt ℝ 2 s x) (hg : levelGrad s x ≠ 0)
    (hi : ∀ᵐ y ∂volume.restrict Ω, y ∈ U → s y < 0)
    (ho : ∀ᵐ y ∂μ, y ∈ U → s y ≤ 0) :
    ∃ C : SupportingChart Ω μ,
      (∀ᶠ y in 𝓝 x, C.s y = s y ∧ C.n y = levelNormal s y ∧ C.w y = 1) ∧
      ∀ y ∉ U, C.s y = -1 ∧ C.n y = 0 ∧ C.w y = 0 := by
  let V := U ∩ {y | levelGrad s y ≠ 0}
  have hV : V ∈ 𝓝 x :=
    inter_mem hU ((contDiffAt_levelGrad hs).continuousAt.eventually_ne hg)
  have hm : ∀ y ∈ V, ∃ a : ℝ, 0 ≤ a ∧ levelGrad s y = a • levelNormal s y := by
    intro y hy
    have hp := levelGrad_norm_pos hy.2
    exact ⟨_, hp.le, (smul_inv_smul₀ hp.ne' _).symm⟩
  obtain ⟨C, hnear, hfar⟩ := exists_supportingChart_of_local hV (hs.of_le (by norm_num))
    (contDiffAt_levelNormal hs hg) (hi.mono fun _ h hy => h hy.1)
    (ho.mono fun _ h hy => h hy.1) (fun _ hy => levelNormal_unit hy.2)
    (ae_of_all _ hm)
  exact ⟨C, hnear, fun y hy => hfar y fun h => hy h.1⟩

/-- A local strict sublevel description implies nonpositivity on the closure
and equality on the frontier. Shrink to an open neighborhood of continuity. -/
private theorem local_sublevel_signs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {D W : Set E} {f : E → ℝ}
    (hW : W ∈ 𝓝 p) (hf : ContDiffAt ℝ 2 f p) (hD : ∀ q ∈ W, q ∈ D ↔ f q < 0) :
    ∃ V ∈ 𝓝 p, V ⊆ W ∧ IsOpen V ∧ ContinuousOn f V ∧
      (∀ q ∈ closure D, q ∈ V → f q ≤ 0) ∧ (∀ q ∈ frontier D, q ∈ V → f q = 0) := by
  obtain ⟨V, hsub, hV, hp⟩ := _root_.mem_nhds_iff.mp (inter_mem hW (hf.eventually (by simp)))
  have hc : ContinuousOn f V := fun _ hq =>
    (show ContDiffAt ℝ 2 f _ from (hsub hq).2).continuousAt.continuousWithinAt
  have hle (q : E) (hq : q ∈ closure D) (hv : q ∈ V) : f q ≤ 0 := by
    by_contra! hpos
    obtain ⟨r, ⟨hr, hfr⟩, hd⟩ := _root_.mem_closure_iff.mp hq _
      (hc.isOpen_inter_preimage hV (isOpen_Ioi (a := (0 : ℝ)))) ⟨hv, hpos⟩
    exact (hD r (hsub hr).1 |>.mp hd).not_ge (le_of_lt hfr)
  refine ⟨V, hV.mem_nhds hp, fun _ hq => (hsub hq).1, hV, hc, hle, ?_⟩
  intro q hq hv
  refine le_antisymm (hle q hq.1 hv) (le_of_not_gt fun hneg => hq.2 ?_)
  have hsub' : V ∩ f ⁻¹' Iio 0 ⊆ D := fun r hr => (hD r (hsub hr.1).1).mpr hr.2
  exact interior_maximal hsub' (hc.isOpen_inter_preimage hV isOpen_Iio) ⟨hv, hneg⟩

private theorem measurableSet_local_neg (hU : IsOpen U) (hs : ContinuousOn s U) :
    MeasurableSet {y | y ∈ U → s y < 0} := by
  have ha := hs.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
  convert hU.measurableSet.compl.union ha.measurableSet using 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_compl_iff, mem_inter_iff, mem_Iio]
  tauto

section Cover

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {X N : α → Vec3}

/-- A chart with empty active set supplies an index even for an empty patch. -/
private def inactiveChart (Ω : Set Vec3) (μ : Measure Vec3) : SupportingChart Ω μ where
  s := fun _ => -1
  n := fun _ => 0
  w := fun _ => 0
  hs := contDiff_const
  hn := contDiff_const
  hw := contDiff_const
  hw0 := fun _ => le_rfl
  inside := ae_of_all _ fun _ => neg_one_lt_zero
  outside := ae_of_all _ fun _ => neg_one_lt_zero.le
  unit := by simp
  gradient := by simp

/-- Extract charts for a possibly parametrized boundary. Each chart must agree
with the supplied normal almost everywhere on a neighborhood. The exceptional
set can depend on the chart. We first select countably many open neighborhoods
and only then intersect their full-measure sets. -/
theorem exists_countable_chart_cover
    (hloc : ∀ᵐ a ∂ν, ∃ C : SupportingChart Ω μ, ∃ V ∈ 𝓝 (X a),
      ∀ᵐ b ∂ν, X b ∈ V → C.s (X b) = 0 ∧ 0 < C.w (X b) ∧ C.n (X b) = N b) :
    ∃ C : ℕ → SupportingChart Ω μ,
      ∀ᵐ a ∂ν, ∃ i, (C i).s (X a) = 0 ∧ 0 < (C i).w (X a) ∧ (C i).n (X a) = N a := by
  let P (C : SupportingChart Ω μ) (a : α) :=
    C.s (X a) = 0 ∧ 0 < C.w (X a) ∧ C.n (X a) = N a
  let I := {i : SupportingChart Ω μ × Set Vec3 // IsOpen i.2 ∧ ∀ᵐ a ∂ν, X a ∈ i.2 → P i.1 a}
  let A (i : I) := i.val.2
  let _ : Nonempty I := ⟨⟨(inactiveChart Ω μ, ∅), isOpen_empty, by simp⟩⟩
  have hmem : ∀ᵐ a ∂ν, X a ∈ ⋃ i, A i := by
    filter_upwards [hloc] with a ha
    obtain ⟨C, V, hV, hC⟩ := ha
    have hi : ∀ᵐ b ∂ν, X b ∈ interior V → P C b :=
      hC.mono fun _ h hb => h (interior_subset hb)
    exact mem_iUnion.mpr ⟨⟨(C, interior V), isOpen_interior, hi⟩, mem_interior_iff_mem_nhds.mpr hV⟩
  obtain ⟨c, hc⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, A i)).indexed_countable_subcover
    A (fun i => i.property.1) Subset.rfl
  have hall : ∀ᵐ a ∂ν, ∀ i, X a ∈ A (c i) → P (c i).val.1 a :=
    ae_all_iff.mpr fun i => (c i).property.2
  refine ⟨fun i => (c i).val.1, ?_⟩
  filter_upwards [hmem, hall] with a ha h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc ha)
  exact ⟨i, h i hi⟩

/-- Local C² geometry at almost every point of a boundary patch parametrized by
`X`. The sign conditions use body volume and the entire boundary measure `μ`.
Only the last condition uses the patch measure `ν` and its supplied normal `N`. -/
def LocalDefiningFunctions (Ω : Set Vec3) (μ : Measure Vec3)
    (ν : Measure α) (X N : α → Vec3) : Prop :=
  ∀ᵐ a ∂ν, ∃ U ∈ 𝓝 (X a), ∃ s : Vec3 → ℝ,
    ContDiffAt ℝ 2 s (X a) ∧ levelGrad s (X a) ≠ 0 ∧
    (∀ᵐ y ∂volume.restrict Ω, y ∈ U → s y < 0) ∧
    (∀ᵐ y ∂μ, y ∈ U → s y ≤ 0) ∧
    ∀ᵐ b ∂ν, X b ∈ U → s (X b) = 0 ∧ levelNormal s (X b) = N b

/-- The usual local description of a domain by a strict sublevel set suffices
when the boundary measure is carried by the closure and the patch lies on
the frontier, both up to null sets. -/
theorem LocalDefiningFunctions.of_frontier
    (hμ : ∀ᵐ y ∂μ, y ∈ closure Ω) (hν : ∀ᵐ a ∂ν, X a ∈ frontier Ω)
    (hloc : ∀ᵐ a ∂ν, ∃ U ∈ 𝓝 (X a), ∃ s : Vec3 → ℝ,
      ContDiffAt ℝ 2 s (X a) ∧ levelGrad s (X a) ≠ 0 ∧
      (∀ y ∈ U, y ∈ Ω ↔ s y < 0) ∧
      ∀ᵐ b ∂ν, X b ∈ U → levelNormal s (X b) = N b) :
    LocalDefiningFunctions Ω μ ν X N := by
  unfold LocalDefiningFunctions
  filter_upwards [hloc] with a ha
  obtain ⟨U, hU, s, hs, hg, hi, hn⟩ := ha
  obtain ⟨V, hV, hsub, hv, hc, hle, he⟩ := local_sublevel_signs hU hs hi
  refine ⟨V, hV, s, hs, hg, ?_, hμ.mono hle, ?_⟩
  · exact (ae_restrict_iff (measurableSet_local_neg hv hc)).mpr
      (ae_of_all _ fun y hy hyV => (hi y (hsub hyV)).mp hy)
  · filter_upwards [hν, hn] with b hb hn'
    exact fun hy => ⟨he _ hb hy, hn' (hsub hy)⟩

theorem LocalDefiningFunctions.chart_cover (h : LocalDefiningFunctions Ω μ ν X N) :
    ∃ C : ℕ → SupportingChart Ω μ,
      ∀ᵐ a ∂ν, ∃ i, (C i).s (X a) = 0 ∧ 0 < (C i).w (X a) ∧ (C i).n (X a) = N a := by
  apply exists_countable_chart_cover
  filter_upwards [h] with a ha
  obtain ⟨U, hU, s, hs, hg, hi, ho, hN⟩ := ha
  obtain ⟨C, hc, _⟩ := exists_supportingChart_of_contDiffAt_two hU hs hg hi ho
  refine ⟨C, U ∩ {y | C.s y = s y ∧ C.n y = levelNormal s y ∧ C.w y = 1}, inter_mem hU hc, ?_⟩
  filter_upwards [hN] with b hb
  rintro ⟨hu, hs', hn', hw⟩
  exact ⟨hs'.trans (hb hu).1, hw.symm ▸ zero_lt_one, hn'.trans (hb hu).2⟩

end Cover

/-- Weak transmission on a patch described by local C² functions. -/
theorem trace_on_local_patches [IsFiniteMeasure μ] {ν : Measure Vec3} {N : Vec3 → Vec3}
    {σ : Vec3 → Mat3} {b t : Vec3 → Vec3} {φ : ℝ}
    (hν : ν ≤ μ) (hloc : LocalDefiningFunctions Ω μ ν id N)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hGG : SatisfiesGaussGreen Ω μ σ b t) (hI : TestIntegrals Ω μ σ b t)
    (hMC : ∀ᵐ y ∂volume.restrict Ω, InMohrCoulombZero φ (σ y)) :
    ∀ᵐ y ∂ν, ConeTrace φ (N y) (t y) := by
  obtain ⟨C, hc⟩ := hloc.chart_cover
  exact trace_on_cover hν C hc hφ hGG hI hMC

section Wall

variable {D : Set Vec2} {ν : Measure Vec2} {H : ℝ} {m : Vec2 → Vec2}
    {f : Vec2 → ℝ} {V : Set Vec2}

private def horizLinear : Vec3 →L[ℝ] Vec2 := LinearMap.toContinuousLinearMap
  { toFun := horiz
    map_add' := by intro u v; ext i; fin_cases i <;> rfl
    map_smul' := by intro a u; ext i; fin_cases i <;> rfl }

private theorem proj_mkVec3 (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

theorem levelGrad_comp_horiz (hf : DifferentiableAt ℝ f (horiz x)) :
    levelGrad (f ∘ horiz) x = horizVec3 (horizontalGradient f (horiz x)) := by
  have hh : HasFDerivAt horiz horizLinear x := horizLinear.hasFDerivAt
  ext j
  unfold levelGrad
  rw [(hf.hasFDerivAt.comp x hh).fderiv, ContinuousLinearMap.comp_apply,
    ← dotProduct_horizontalGradient]
  change dotProduct _ (horiz (Pi.single j 1)) = _
  fin_cases j <;> simp [dotProduct, Fin.sum_univ_two, horiz, horizVec3]

/-- Outward planar normal for the convention `f < 0` in the cross-section. -/
def planarLevelNormal (f : Vec2 → ℝ) (p : Vec2) : Vec2 :=
  (vec2Norm (horizontalGradient f p))⁻¹ • horizontalGradient f p

theorem levelNormal_comp_horiz (hf : DifferentiableAt ℝ f (horiz x)) :
    levelNormal (f ∘ horiz) x = horizVec3 (planarLevelNormal f (horiz x)) := by
  rw [levelNormal, levelGrad_comp_horiz hf, planarLevelNormal]
  generalize horizontalGradient f (horiz x) = v
  ext i
  fin_cases i <;> simp [vec3Norm, vec3NormSq, vec2Norm, vec2NormSq, horizVec3,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The planar defining function controls the sign on the top and floor as
well as on the lateral surface. Only continuity on the open patch is used
for measurability of the inequalities. -/
private theorem silo_level_signs (hV : IsOpen V) (hf : ContinuousOn f V)
    (hi : ∀ q ∈ D, q ∈ V → f q < 0) (ho : ∀ᵐ q ∂ν, q ∈ V → f q ≤ 0) :
    (∀ᵐ y ∂volume.restrict (siloDomain D H), horiz y ∈ V → f (horiz y) < 0) ∧
    (∀ᵐ y ∂siloBoundaryMeasure D ν H, horiz y ∈ V → f (horiz y) ≤ 0) := by
  have hh : Continuous horiz := horizLinear.continuous
  have hm : MeasurableSet {y : Vec3 | horiz y ∈ V → f (horiz y) < 0} :=
    measurableSet_local_neg (hV.preimage hh) (hf.comp hh.continuousOn (mapsTo_preimage _ _))
  have hm' : MeasurableSet {y : Vec3 | horiz y ∈ V → f (horiz y) ≤ 0} := by
    have ha := hf.isOpen_inter_preimage hV (isOpen_Ioi (a := (0 : ℝ)))
    convert ha.measurableSet.compl.preimage hh.measurable using 1
    ext y
    simp [imp_iff_not_or]
  have hcap (z : ℝ) : ∀ᵐ p ∂volume.restrict D,
      horiz (mkVec3 p z) ∈ V → f (horiz (mkVec3 p z)) ≤ 0 := by
    apply (ae_restrict_iff (hm'.preimage (measurable_mkVec3_const z))).mpr
    filter_upwards with p
    rw [proj_mkVec3]
    exact fun hp hv => (hi p hp hv).le
  constructor
  · exact (ae_restrict_iff hm).mpr (ae_of_all _ fun _ hy => hi _ hy.1)
  · rw [siloBoundaryMeasure, ae_add_measure_iff, ae_add_measure_iff, siloTopMeasure,
      siloBotMeasure, siloWallMeasure, ae_map_iff (measurable_mkVec3_const 0).aemeasurable hm',
      ae_map_iff (measurable_mkVec3_const H).aemeasurable hm',
      ae_map_iff measurable_mkVec3_prod.aemeasurable hm']
    refine ⟨⟨hcap 0, hcap H⟩, ?_⟩
    simp only [proj_mkVec3]
    exact Measure.quasiMeasurePreserving_fst.ae ho

/-- Purely planar local data. The boundary measure may ignore the corners
between smooth arcs, and the prescribed normal need only agree almost
everywhere on each arc. -/
def PlanarDefiningFunctions (D : Set Vec2) (ν : Measure Vec2) (m : Vec2 → Vec2) : Prop :=
  ∀ᵐ p ∂ν, ∃ U ∈ 𝓝 p, ∃ f : Vec2 → ℝ,
    ContDiffAt ℝ 2 f p ∧ horizontalGradient f p ≠ 0 ∧
    (∀ q ∈ D, q ∈ U → f q < 0) ∧
    ∀ᵐ q ∂ν, q ∈ U → f q = 0 ∧ planarLevelNormal f q = m q

/-- On the planar frontier, the defining equation follows from the local
sublevel description. -/
theorem PlanarDefiningFunctions.of_frontier (hν : ∀ᵐ p ∂ν, p ∈ frontier D)
    (hloc : ∀ᵐ p ∂ν, ∃ U ∈ 𝓝 p, ∃ f : Vec2 → ℝ,
      ContDiffAt ℝ 2 f p ∧ horizontalGradient f p ≠ 0 ∧
      (∀ q ∈ U, q ∈ D ↔ f q < 0) ∧
      ∀ᵐ q ∂ν, q ∈ U → planarLevelNormal f q = m q) :
    PlanarDefiningFunctions D ν m := by
  unfold PlanarDefiningFunctions
  filter_upwards [hloc] with p hp
  obtain ⟨U, hU, f, hf, hg, hi, hn⟩ := hp
  obtain ⟨V, hV, hsub, _, _, _, he⟩ := local_sublevel_signs hU hf hi
  refine ⟨V, hV, f, hf, hg, fun q hq hv => (hi q (hsub hv)).mp hq, ?_⟩
  filter_upwards [hν, hn] with q hq hn'
  exact fun hv => ⟨he q hq hv, hn' (hsub hv)⟩

/-- Lift each planar defining function to a vertical one, locally at every
depth above the given perimeter point. -/
theorem PlanarDefiningFunctions.lift (h : PlanarDefiningFunctions D ν m) (H : ℝ) :
    LocalDefiningFunctions (siloDomain D H) (siloBoundaryMeasure D ν H)
      (wallArea ν H) (fun pz => mkVec3 pz.1 pz.2) (fun pz => horizVec3 (m pz.1)) := by
  have hh : ContDiff ℝ 2 horiz := horizLinear.contDiff
  unfold LocalDefiningFunctions
  apply Measure.quasiMeasurePreserving_fst.ae h |>.mono
  rintro ⟨p, z⟩ ⟨U, hU, f, hf, hg, hi, ho⟩
  obtain ⟨V, hsub, hV, hp⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hU (hf.eventually (by simp)))
  have hd (q : Vec2) (hq : q ∈ V) : ContDiffAt ℝ 2 f q := (hsub hq).2
  have hs := silo_level_signs (H := H) hV
    (show ContinuousOn f V from fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq hv => hi q hq (hsub hv).1)
    (ho.mono fun _ hq hv => (hq (hsub hv).1).1.le)
  refine ⟨horiz ⁻¹' V, (hV.preimage hh.continuous).mem_nhds ?_, f ∘ horiz,
    ?_, ?_, hs.1, hs.2, ?_⟩
  · exact mem_preimage.mpr (by simpa only [proj_mkVec3] using hp)
  · exact ContDiffAt.comp _ (by simpa only [proj_mkVec3] using hf) hh.contDiffAt
  · have hd' : DifferentiableAt ℝ f (horiz (mkVec3 p z)) := by
      rw [proj_mkVec3]
      exact hf.differentiableAt (by norm_num)
    change levelGrad (f ∘ horiz) (mkVec3 p z) ≠ 0
    rw [levelGrad_comp_horiz hd', proj_mkVec3]
    intro he
    apply hg
    ext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
  · apply (Measure.quasiMeasurePreserving_fst.ae ho).mono
    rintro ⟨q, t⟩ hq
    simp only [mem_preimage, Function.comp_apply, proj_mkVec3]
    intro hv
    have he := hq (hsub hv).1
    refine ⟨he.1, ?_⟩
    have hd' : DifferentiableAt ℝ f (horiz (mkVec3 q t)) := by
      rw [proj_mkVec3]
      exact (hd q hv).differentiableAt (by norm_num)
    rw [levelNormal_comp_horiz hd', proj_mkVec3, he.2]

/-- Direct specialization to local three-dimensional data on the wall. -/
theorem WallCharts.of_local
    (h : LocalDefiningFunctions (siloDomain D H) (siloBoundaryMeasure D ν H)
      (wallArea ν H) (fun pz => mkVec3 pz.1 pz.2) (fun pz => horizVec3 (m pz.1))) :
    WallCharts D ν H m :=
  h.chart_cover

/-- The countable wall chart hypothesis follows from local C² cross-section data. -/
theorem WallCharts.of_planar (h : PlanarDefiningFunctions D ν m) (H : ℝ) :
    WallCharts D ν H m :=
  WallCharts.of_local (h.lift H)

end Wall

end GranularArching
