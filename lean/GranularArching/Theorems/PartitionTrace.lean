-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Pieces
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Existence of a normal traction on a finite partition

Sum the piecewise Green formulas as integrals against Euclidean area.
Compactly supported tests in the open body detect the entire interior
part of that sum. Weak divergence makes it zero, leaving a density on
the exterior frontier for every lift of the boundary data.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology ContDiff
open MeasureTheory Set Filter

namespace GranularArching

/-- Rowwise distributional divergence, using only tests supported inside the body.
Integrability of the fields is supplied separately. -/
def HasWeakRowDiv (Ω : Set Vec3) (σ : Vec3 → Mat3) (b : Vec3 → Vec3) : Prop :=
  ∀ u : Vec3 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ Ω →
    ∀ i : Fin 3, (∫ x in Ω, u x * b x i) +
      (∫ x in Ω, dotProduct (levelGrad u x) (σ x i)) = 0

variable {r : ℕ} {Ω S : Set Vec3} {P : Fin r → Set Vec3}
    {σ : Vec3 → Mat3} {t b b' : Vec3 → Vec3} {T : Fin r → Vec3 → Vec3}

/-- The sum counts every piece whose frontier contains the point. -/
def partitionTraction (P : Fin r → Set Vec3) (T : Fin r → Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ∑ j, (frontier (P j)).indicator (T j) x

/-- Interior tests restrict to every subdomain. -/
theorem HasWeakRowDiv.restrict (h : HasWeakRowDiv Ω σ b) (hs : S ⊆ Ω) :
    HasWeakRowDiv S σ b := by
  intro u hu hc ht i
  have he (A : Set Vec3) (ha : tsupport u ⊆ A) :
      (∫ x in A, u x * b x i) + (∫ x in A, dotProduct (levelGrad u x) (σ x i)) =
        (∫ x, u x * b x i) + (∫ x, dotProduct (levelGrad u x) (σ x i)) := by
    congr 1
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (mt (@ha x) hx), zero_mul]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : levelGrad u x = 0 := by
        ext j
        unfold levelGrad
        rw [fderiv_of_notMem_tsupport ℝ (mt (@ha x) hx)]
        rfl
      rw [hz, zero_dotProduct]
  rw [he S ht, ← he Ω (ht.trans hs)]
  exact h u hu hc (ht.trans hs) i

/-- An ambient weak normal supplies distributional equilibrium in the interior. -/
theorem HDivTraction.hasWeakRowDiv (h : HDivTraction Ω σ b t) : HasWeakRowDiv Ω σ b := by
  intro u hu _ ht i
  have hu' : ContDiff ℝ 1 u := contDiff_infty.mp hu 1
  rw [h.pairing univ isOpen_univ (subset_univ _) u hu'.contDiffOn i]
  apply integral_eq_zero_of_ae
  filter_upwards [boundaryArea_supported Ω] with x hx
  have hx' : x ∉ tsupport u := fun hm => hx.2 (h.openSet.interior_eq.symm ▸ ht hm)
  simp [image_eq_zero_of_notMem_tsupport hx']

/-- An integrable distributional divergence is unique on an open set. -/
theorem HasWeakRowDiv.eq_ae (h : HasWeakRowDiv Ω σ b) (h' : HasWeakRowDiv Ω σ b')
    (ho : IsOpen Ω) (hb : ∀ i, IntegrableOn (fun x => b x i) Ω volume)
    (hb' : ∀ i, IntegrableOn (fun x => b' x i) Ω volume) :
    b =ᵐ[volume.restrict Ω] b' := by
  have he (i : Fin 3) : ∀ᵐ x ∂volume.restrict Ω, b x i - b' x i = 0 := by
    have hi : Integrable (fun x => b x i - b' x i) (volume.restrict Ω) := (hb i).sub (hb' i)
    have he := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.integrableOn.locallyIntegrableOn
    apply Filter.Eventually.mp (ae_restrict_mem ho.measurableSet)
    apply he
    intro u hu hc ht
    have hi₁ := (hb i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hu.continuous hc
    have hi₂ := (hb' i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hu.continuous hc
    simp only [smul_eq_mul] at hi₁ hi₂ ⊢
    simp_rw [mul_sub]
    rw [integral_sub hi₁ hi₂, sub_eq_zero]
    exact add_right_cancel ((h u hu hc ht i).trans (h' u hu hc ht i).symm)
  filter_upwards [ae_all_iff.mpr he] with x hx using funext fun i => sub_eq_zero.mp (hx i)

private lemma partition_memLp (hv : volume.restrict Ω = ∑ j, volume.restrict (P j))
    {f : Vec3 → ℝ} (hf : ∀ j, MemLp f 2 (volume.restrict (P j))) :
    MemLp f 2 (volume.restrict Ω) := by
  rw [hv]
  suffices ∀ s : Finset (Fin r), MemLp f 2 (∑ j ∈ s, volume.restrict (P j)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j).add_measure ih

/-- An open set covered up to volume zero by finitely many bounded pieces
is contained in the union of their closures. -/
private lemma partition_geometry (ho : IsOpen Ω) (hp : ∀ j, HDivTraction (P j) σ b (T j))
    (hs : ∀ j, P j ⊆ Ω) (hv : volume.restrict Ω = ∑ j, volume.restrict (P j)) :
    Bornology.IsBounded Ω ∧ IsFiniteMeasure (boundaryArea Ω) := by
  let K := ⋃ j, closure (P j)
  have hc : IsCompact K := isCompact_iUnion fun j => (hp j).bounded.isCompact_closure
  have hk : Ω ⊆ K := by
    intro x hx
    by_contra hx'
    have ha := ho.inter hc.isClosed.isOpen_compl
    have hpos := ha.measure_pos volume (show (Ω ∩ Kᶜ).Nonempty from ⟨x,hx,hx'⟩)
    apply hpos.ne'
    rw [← inter_eq_self_of_subset_left (show Ω ∩ Kᶜ ⊆ Ω from inter_subset_left),
      ← Measure.restrict_apply ha.measurableSet, hv, sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Measure.restrict_apply ha.measurableSet, show (Ω ∩ Kᶜ) ∩ P j = ∅ from
      eq_empty_iff_forall_notMem.mpr fun y hy =>
        hy.1.2 (mem_iUnion.mpr ⟨j,subset_closure hy.2⟩), measure_empty]
  have hfr : frontier Ω ⊆ ⋃ j, frontier (P j) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (closure_minimal hk hc.isClosed hx.1)
    exact mem_iUnion.mpr ⟨j,hj,fun hi => hx.2 (interior_mono (hs j) hi)⟩
  refine ⟨hc.isBounded.subset hk,⟨?_⟩⟩
  rw [boundaryArea, Measure.restrict_apply_univ]
  apply measure_lt_top_mono hfr
  have hfin (j : Fin r) : euclideanArea (frontier (P j)) < ⊤ := by
    simpa [boundaryArea] using (hp j).area.measure_univ_lt_top
  simpa using (measure_biUnion_lt_top (μ := euclideanArea) (f := fun j => frontier (P j))
    (finite_univ (α := Fin r)) (fun j _ => hfin j))

private lemma weighted_integrable {μ : Measure Vec3} {u f : Vec3 → ℝ}
    (hc : IsCompact (closure Ω)) (hm : MeasurableSet S) (hs : S ⊆ closure Ω)
    (hu : ContinuousOn u (closure Ω)) (hf : Integrable f (μ.restrict S)) :
    Integrable (fun x => u x * f x) (μ.restrict S) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hu
  exact hf.bdd_mul ((hu.mono hs).aestronglyMeasurable hm) (c := M)
    (ae_restrict_of_forall_mem hm fun x hx => hM x (hs hx))

/-- All surfaces use restrictions of the same area measure, even when
different pieces meet on sets of positive area. -/
private lemma partition_area_sum (hp : ∀ j, HDivTraction (P j) σ b (T j))
    (hs : ∀ j, P j ⊆ Ω) {u : Vec3 → ℝ} (hu : ContinuousOn u (closure Ω)) (i : Fin 3) :
    Integrable (fun x => u x * partitionTraction P T x i) euclideanArea ∧
    (∫ x, u x * partitionTraction P T x i ∂euclideanArea) =
      ∑ j, ∫ x, u x * T j x i ∂boundaryArea (P j) := by
  let f := fun (j : Fin r) => (frontier (P j)).indicator (fun x => u x * T j x i)
  have he : (fun x => u x * partitionTraction P T x i) = fun x => ∑ j, f j x := by
    ext x
    rw [partitionTraction, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x ∈ frontier (P j) <;> simp [f,hx]
  have hi (j : Fin r) : Integrable (f j) euclideanArea := by
    unfold f
    rw [integrable_indicator_iff isClosed_frontier.measurableSet]
    exact weighted_integrable (hp j).bounded.isCompact_closure isClosed_frontier.measurableSet
      frontier_subset_closure (hu.mono (closure_mono (hs j))) ((hp j).trace i)
  rw [he, integral_finsetSum _ (fun j _ => hi j)]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), Finset.sum_congr rfl ?_⟩
  intro j _
  exact integral_indicator isClosed_frontier.measurableSet

private lemma partition_pairing (hp : ∀ j, HDivTraction (P j) σ b (T j))
    (hs : ∀ j, P j ⊆ Ω) (hv : volume.restrict Ω = ∑ j, volume.restrict (P j))
    {U : Set Vec3} (hU : IsOpen U) (hΩ : closure Ω ⊆ U)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ 1 u U) (i : Fin 3) :
    (∫ x in Ω, u x * b x i) + (∫ x in Ω, dotProduct (levelGrad u x) (σ x i)) =
      ∫ x, u x * partitionTraction P T x i ∂euclideanArea := by
  have hj (j : Fin r) : closure (P j) ⊆ U := (closure_mono (hs j)).trans hΩ
  have hb (j : Fin r) : IntegrableOn (fun x => u x * b x i) (P j) volume :=
    weighted_integrable (hp j).bounded.isCompact_closure (hp j).openSet.measurableSet
      subset_closure (hu.continuousOn.mono (hj j)) (((hp j).body rfl).force i)
  have hg (j : Fin r) :
      IntegrableOn (fun x => dotProduct (levelGrad u x) (σ x i)) (P j) volume := by
    exact integrable_finsetSum Finset.univ fun k _ =>
      weighted_integrable (hp j).bounded.isCompact_closure (hp j).openSet.measurableSet
        subset_closure (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono (hj j)).clm_apply
          continuousOn_const) (((hp j).body rfl).stress i k)
  rw [(partition_area_sum hp hs (hu.continuousOn.mono hΩ) i).2, hv,
    integral_finsetSum_measure (fun j _ => hb j), integral_finsetSum_measure (fun j _ => hg j),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (hp j).pairing U hU (hj j) u hu i

private lemma partition_integrable (hp : ∀ j, HDivTraction (P j) σ b (T j)) (i : Fin 3) :
    Integrable (fun x => partitionTraction P T x i) euclideanArea := by
  simpa only [one_mul] using
    (partition_area_sum hp (fun _ => subset_univ _) (u := fun _ => 1) continuousOn_const i).1

/-- The total density vanishes away from the exterior frontier. On interior
interfaces this follows from the distributional equation, without any
hypothesis on the number of adjoining pieces or their individual normals. -/
theorem partitionTraction_vanishes_off_frontier (ho : IsOpen Ω) (hd : HasWeakRowDiv Ω σ b)
    (hp : ∀ j, HDivTraction (P j) σ b (T j)) (hs : ∀ j, P j ⊆ Ω)
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j)) :
    ∀ᵐ x ∂euclideanArea, x ∉ frontier Ω → partitionTraction P T x = 0 := by
  have hi (i : Fin 3) : ∀ᵐ x ∂euclideanArea, x ∈ Ω → partitionTraction P T x i = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (partition_integrable hp i).integrableOn.locallyIntegrableOn
    intro u hu hc ht
    have hu' : ContDiff ℝ 1 u := contDiff_infty.mp hu 1
    exact (partition_pairing hp hs hv isOpen_univ (subset_univ _) hu'.contDiffOn i).symm.trans
      (hd u hu hc ht i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  intro hfr
  by_cases h : x ∈ closure Ω
  · have hxΩ : x ∈ Ω := by
      by_contra he
      exact hfr ⟨h,fun hm => he (interior_subset hm)⟩
    exact funext fun i => hx i hxΩ
  · apply Finset.sum_eq_zero
    intro j _
    exact indicator_of_notMem (fun hj => h (closure_mono (hs j) (frontier_subset_closure hj))) _

/-- Glue finitely many weak normals on a volume partition of an open set.
The only global equilibrium input uses compactly supported interior tests.
The exterior L¹ density, finite area and L² volume bounds are consequences. -/
theorem HDivTraction.of_partition (ho : IsOpen Ω) (hd : HasWeakRowDiv Ω σ b)
    (hp : ∀ j, HDivTraction (P j) σ b (T j)) (hs : ∀ j, P j ⊆ Ω)
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j)) :
    HDivTraction Ω σ b (partitionTraction P T) := by
  obtain ⟨hb,ha⟩ := partition_geometry ho hp hs hv
  refine ⟨ho,hb,ha,fun i k => partition_memLp hv (fun j => (hp j).stress i k),
    fun i => partition_memLp hv (fun j => (hp j).force i),
    fun i => (partition_integrable hp i).integrableOn,?_⟩
  intro U hU hΩ u hu i
  rw [partition_pairing hp hs hv hU hΩ hu i, boundaryArea]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [partitionTraction_vanishes_off_frontier ho hd hp hs hv] with x hx
  intro hfr
  simp [hx hfr]

/-- On any smooth piece the classical divergence agrees almost everywhere
with the prescribed force. Values of the smooth extension off the piece
do not constrain the ambient stress. -/
theorem HasWeakRowDiv.rowDiv_eq_on_piece {F : Vec3 → Mat3} {n : Vec3 → Vec3} {U : Set Vec3}
    (hd : HasWeakRowDiv Ω σ b) (hb : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict Ω))
    (hp : FluxGeometry S n) (hsub : S ⊆ Ω) (hu : IsOpen U) (hcl : closure S ⊆ U)
    (hf : ∀ i k, ContDiffOn ℝ 1 (fun x => F x i k) U)
    (hs : F =ᵐ[volume.restrict S] σ) :
    rowDiv F =ᵐ[volume.restrict S] b := by
  have ht := (hp.smooth hu hcl hf).replace_interior hs Filter.EventuallyEq.rfl
  let _ := ht.finite_volume
  exact ht.hasWeakRowDiv.eq_ae (hd.restrict hsub) hp.openSet (ht.body rfl).force
    (fun i => ((hb i).mono_measure (Measure.restrict_mono_set volume hsub)).integrable
      (by norm_num))

variable {n : Fin r → Vec3 → Vec3} {F : Fin r → Vec3 → Mat3} {U : Fin r → Set Vec3}

/-- A finite piecewise C¹ stress with L² distributional divergence has
an L¹ normal traction on the open body's frontier. The pieces supply
the L² stress bounds and their classical tractions. No geometry of
the exterior normal or matching condition on the interfaces is required. -/
theorem HDivTraction.of_smooth_partition (ho : IsOpen Ω) (hd : HasWeakRowDiv Ω σ b)
    (hb : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict Ω))
    (hp : ∀ j, FluxGeometry (P j) (n j)) (hsub : ∀ j, P j ⊆ Ω)
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j))
    (hu : ∀ j, IsOpen (U j)) (hcl : ∀ j, closure (P j) ⊆ U j)
    (hf : ∀ j i k, ContDiffOn ℝ 1 (fun x => F j x i k) (U j))
    (hs : ∀ j, F j =ᵐ[volume.restrict (P j)] σ) :
    HDivTraction Ω σ b (partitionTraction P (fun j x => (F j x).mulVec (n j x))) := by
  refine HDivTraction.of_partition ho hd (fun j => ?_) hsub hv
  exact ((hp j).smooth (hu j) (hcl j) (hf j)).replace_interior (hs j)
    (hd.rowDiv_eq_on_piece hb (hp j) (hsub j) (hu j) (hcl j) (hf j) (hs j))

/-- For an eikonal solid the constructed traction has the roof representation.
Unique adjacency is used only on the open sloping roof. -/
theorem roof_representation_of_smooth_partition
    {N : Vec3 → Vec3} {D : Set Vec2} {H φ c : ℝ}
    (hD : IsOpen D) (hne : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hd : HasWeakRowDiv (eikonalSolid D H φ) σ b)
    (hb : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict (eikonalSolid D H φ)))
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hg : FluxGeometry (eikonalSolid D H φ) N)
    (hp : ∀ j, FluxGeometry (P j) (n j))
    (hsub : ∀ j, P j ⊆ eikonalSolid D H φ)
    (hv : volume.restrict (eikonalSolid D H φ) = ∑ j, volume.restrict (P j))
    (hu : ∀ j, IsOpen (U j)) (hcl : ∀ j, closure (P j) ⊆ U j)
    (hf : ∀ j i k, ContDiffOn ℝ 1 (fun x => F j x i k) (U j))
    (hs : ∀ j, F j =ᵐ[volume.restrict (P j)] σ)
    (huniq : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H → ∃! j, x ∈ frontier (P j))
    (hn : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      N x 2 < 0 ∧ ∀ v : Vec2,
        dotProduct (N x) (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0) :
    HasEikonalRoofRepresentation D H φ c σ b
      (partitionTraction P (fun j x => (F j x).mulVec (n j x))) := by
  have ht := HDivTraction.of_smooth_partition hg.openSet hd hb hp hsub hv hu hcl hf hs
  exact roof_representation_of_pieces hD hne hfr hH hφ ha ht hy hg hp hsub hv hu hcl hf hs
    (fun j => hd.rowDiv_eq_on_piece hb (hp j) (hsub j) (hu j) (hcl j) (hf j) (hs j)) huniq hn

end GranularArching
