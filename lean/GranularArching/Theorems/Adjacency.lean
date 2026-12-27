-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.PartitionTrace

/-! # Adjacency of the pieces at a regular exterior boundary

Use the half-density property of each boundary separately. The number
of adjacent pieces is then forced by additivity of volume.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

def ballFraction (S : Set Vec3) (x : Vec3) (a : ℝ) : ℝ :=
  (volume.restrict S).real (openBall3 x a) / volume.real (openBall3 x a)

def HalfDensityBoundary (S : Set Vec3) : Prop :=
  ∀ᵐ x ∂boundaryArea S, Tendsto (ballFraction S x) (𝓝[>] 0) (𝓝 (1/2))

variable {r : ℕ} {Ω : Set Vec3} {P : Fin r → Set Vec3}

private lemma fraction_zero {S : Set Vec3} {x : Vec3} (hx : x ∉ closure S) :
    Tendsto (ballFraction S x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hR,hsub⟩ := closedBall3_subset_of_isOpen isClosed_closure.isOpen_compl hx
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  have he : openBall3 x a ∩ S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,hys⟩
    have hc : y ∈ closedBall3 x R :=
      le_trans (le_of_lt hy) (pow_le_pow_left₀ ha.1.le ha.2.le 2)
    exact hsub hc (subset_closure hys)
  rw [ballFraction, measureReal_def, Measure.restrict_apply (isOpen_openBall3 x a).measurableSet, he]
  simp

/-- Almost every exterior point touches exactly one member of a finite
volume partition by bounded sets with half-density boundaries. -/
theorem unique_adjacent_piece (ho : IsOpen Ω) (hΩ : HalfDensityBoundary Ω)
    (hp : ∀ j, HalfDensityBoundary (P j)) (hb : ∀ j, Bornology.IsBounded (P j))
    (hs : ∀ j, P j ⊆ Ω) (hv : volume.restrict Ω = ∑ j, volume.restrict (P j)) :
    ∀ᵐ x ∂boundaryArea Ω, ∃! j, x ∈ frontier (P j) := by
  classical
  have hd : ∀ᵐ x ∂euclideanArea, ∀ j, x ∈ frontier (P j) →
      Tendsto (ballFraction (P j) x) (𝓝[>] 0) (𝓝 (1/2)) :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' isClosed_frontier.measurableSet).mp (hp j)
  filter_upwards [hΩ,boundaryArea_supported Ω,ae_restrict_of_ae hd] with x hx hf hpart
  have hlim (j) : Tendsto (ballFraction (P j) x) (𝓝[>] 0)
      (𝓝 (if x ∈ frontier (P j) then (1/2 : ℝ) else 0)) := by
    split
    · exact hpart j ‹_›
    · apply fraction_zero
      intro hcl
      exact ‹x ∉ frontier (P j)› ⟨hcl,fun hi => hf.2
        (ho.interior_eq.symm ▸ hs j (interior_subset hi))⟩
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hlim j)
  have he (a : ℝ) : (∑ j, ballFraction (P j) x a) = ballFraction Ω x a := by
    simp only [ballFraction, ← Finset.sum_div, measureReal_def, hv, sum_apply]
    rw [ENNReal.toReal_sum]
    intro j _
    exact ne_of_lt (lt_of_le_of_lt
      (by rw [Measure.restrict_apply (isOpen_openBall3 x a).measurableSet]
          exact measure_mono inter_subset_right) (hb j).measure_lt_top)
  simp_rw [he] at hsum
  have hr := tendsto_nhds_unique hsum hx
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hr
  let J := Finset.univ.filter (fun j => x ∈ frontier (P j))
  have hcard : (J.card : ℝ) = 1 := by unfold J; linarith
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show J.card = 1 by exact_mod_cast hcard)
  have hiff (k) : x ∈ frontier (P k) ↔ k = j := by
    simpa [J] using (show k ∈ J ↔ k ∈ ({j} : Finset _) by rw [hj])
  exact ⟨j,(hiff j).mpr rfl,fun k hk => (hiff k).mp hk⟩

/-- Smooth pieces with half-density boundaries provide the inner trace,
without a separate adjacency assumption or any surface stress input. -/
theorem roof_of_regular_pieces {σ : Vec3 → Mat3} {b : Vec3 → Vec3}
    {n : Fin r → Vec3 → Vec3} {F : Fin r → Vec3 → Mat3} {U : Fin r → Set Vec3}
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
    (hΩ : HalfDensityBoundary (eikonalSolid D H φ)) (hj : ∀ j, HalfDensityBoundary (P j))
    (hn : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      N x 2 < 0 ∧ ∀ v : Vec2,
        dotProduct (N x) (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0) :
    HasEikonalRoofRepresentation D H φ c σ b
      (partitionTraction P (fun j x => (F j x).mulVec (n j x))) := by
  have huniq := unique_adjacent_piece hg.openSet hΩ hj (fun j => (hp j).bounded) hsub hv
  exact roof_representation_of_smooth_partition hD hne hfr hH hφ ha hd hb hy hg hp hsub hv hu hcl
    hf hs (huniq.mono fun _ hx _ => hx) hn

end GranularArching
