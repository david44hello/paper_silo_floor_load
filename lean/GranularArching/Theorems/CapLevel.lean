-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Roof

/-! # The distance level separating the sloping roof from the flat cap -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter

namespace GranularArching

variable {D : Set Vec2} {H φ : ℝ}

/-- At the threshold the elevation touches both zero and the unclipped elevation
from above. If both branches and their maximum are differentiable, their
differentials agree. -/
private lemma fderiv_distBoundary_eq_zero_of_cap_level {p : Vec2}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (heq : distBoundary D p = H * Real.tan φ)
    (hd : DifferentiableAt ℝ (distBoundary D) p)
    (he : DifferentiableAt ℝ (eikonalElevation D H φ) p) :
    fderiv ℝ (distBoundary D) p = 0 := by
  have ht := tan_pos_of_mem_Ioo hφ
  have hdiv : distBoundary D p / Real.tan φ = H := (div_eq_iff ht.ne').mpr heq
  have hz : eikonalElevation D H φ p = 0 := by
    rw [eikonalElevation, eikonalHeight, hdiv, min_self, sub_self]
  have hmin : IsLocalMin (eikonalElevation D H φ) p := by
    apply Eventually.of_forall
    intro x
    rw [hz]
    exact sub_nonneg.mpr (min_le_left _ _)
  have hgap : IsLocalMin (fun x => eikonalElevation D H φ x -
      (H - distBoundary D x / Real.tan φ)) p := by
    apply Eventually.of_forall
    intro x
    simp only [hz, hdiv, sub_self, sub_nonneg]
    exact sub_le_sub_left (min_le_right _ _) _
  simp only [div_eq_mul_inv] at hgap
  have h := hgap.hasFDerivAt_eq_zero
    (he.hasFDerivAt.sub ((hd.hasFDerivAt.mul_const (Real.tan φ)⁻¹).const_sub H))
  rw [hmin.fderiv_eq_zero, zero_sub, neg_neg] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero ht.ne')

/-- The threshold in the cross-section is null by Rademacher's theorem and
the unit norm of the boundary distance gradient. -/
theorem cap_level_null (hD : IsOpen D) (hp : D ≠ Set.univ) (_hH : 0 < H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    volume {p ∈ D | distBoundary D p = H * Real.tan φ} = 0 := by
  obtain ⟨_, hl⟩ := lipschitz_eikonalElevation D H φ
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_differentiableAt_distBoundary D, hl.ae_differentiableAt] with p hd he
  rintro ⟨hpD, heq⟩
  have hu := horizontalGradient_distBoundary_unit hD hp hpD hd
  have hz := fderiv_distBoundary_eq_zero_of_cap_level hφ heq hd he
  simp [horizontalGradient, hz, vec2NormSq] at hu

/-- Almost every point of the cap projection lies strictly beyond the threshold. -/
lemma cap_strict_ae (hD : IsOpen D) (hp : D ≠ Set.univ) (hH : 0 < H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    ∀ᵐ p ∂volume.restrict (eikonalCapProj D H φ), H * Real.tan φ < distBoundary D p := by
  have hm : MeasurableSet (eikonalCapProj D H φ) :=
    hD.measurableSet.diff (measurableSet_eikonalRoofProj hD H φ)
  have hn := measure_eq_zero_iff_ae_notMem.mp (cap_level_null hD hp hH hφ)
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hn] with p hc hne
  exact lt_of_le_of_ne (le_of_not_gt fun h => hc.2 ⟨hc.1, h⟩)
    (fun h => hne ⟨hc.1, h.symm⟩)

end GranularArching
