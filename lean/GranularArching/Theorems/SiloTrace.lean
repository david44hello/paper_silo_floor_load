-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Body
public import GranularArching.Theorems.Unification

/-!
# Geometry and pressure on silo walls and floors

The planar divergence theorem gives strict positivity of each a.e. upper
bound on the support function. Vertical and horizontal applications of
the weak trace theorem supply the effective friction coefficients.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {Ω : Set Vec3} {D : Set Vec2} {ν : Measure Vec2} {μ : Measure Vec3}
    {σ : Vec3 → Mat3} {b t : Vec3 → Vec3} {n : Vec2 → Vec2}
    {φ H R U μb : ℝ}

/-- Planar divergence formula, with outward unit normal n and perimeter measure ν. -/
def PlanarFlux (D : Set Vec2) (ν : Measure Vec2) (n : Vec2 → Vec2) : Prop :=
  ∀ v : Vec2 → Vec2, ContDiff ℝ 1 v →
    (∫ x in D, ∑ i : Fin 2, fderiv ℝ (fun y => v y i) x (Pi.single i 1)) =
    ∫ x, dotProduct (v x) (n x) ∂ν

/-- The support function has positive mean. This also covers a translated origin. -/
theorem support_bound_pos (hD : 0 < volume.real D) (hg : PlanarFlux D ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U) : 0 < U := by
  have he := hg id contDiff_id
  have hd : ∀ x : Vec2, (∑ i : Fin 2, fderiv ℝ (fun y : Vec2 => id y i) x (Pi.single i 1)) = 2 := by
    intro x
    simp only [id_eq, Fin.sum_univ_two, (hasFDerivAt_apply (𝕜 := ℝ) _ x).fderiv]
    norm_num
  simp_rw [hd] at he
  rw [setIntegral_const, smul_eq_mul] at he
  by_contra! hz
  have hn : (∫ p, dotProduct p (n p) ∂ν) ≤ 0 :=
    integral_nonpos_of_ae (hu.mono fun _ hx => hx.trans hz)
  change volume.real D * 2 = ∫ p, dotProduct p (n p) ∂ν at he
  linarith

/-- A flat outlet carries compression. Its shear is bounded by the smaller of the
floor coefficient and the bulk Coulomb coefficient. -/
theorem effective_floor (h : Body Ω μ σ b t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hface : siloBotMeasure D H ≤ μ)
    (hi : ∀ᵐ x ∂volume.restrict Ω, x 2 < H)
    (ho : ∀ᵐ x ∂μ, x 2 ≤ H)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (hfr : ∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) :
    ∀ᵐ p ∂volume.restrict D, 0 ≤ t (mkVec3 p H) 2 ∧
      vec2Norm (horiz (t (mkVec3 p H))) ≤ min μb (Real.tan φ) * t (mkVec3 p H) 2 := by
  let _ := h.finite
  have ht := trace_horizontal (a := 1) (by simp) hface
    (by simpa [sub_neg] using hi) (by simpa [sub_nonpos] using ho) hφ h.gg h.tests hMC
  filter_upwards [ht, hfr] with p hp hf
  simp only [one_mul] at hp
  refine ⟨hp.1, ?_⟩
  rw [min_def]
  split
  · exact hf
  · rw [mul_comm]; exact hp.2

/-- The same estimate for every flat floor, including a hopper outlet. -/
theorem effective_moment (h : Body Ω μ σ b t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hface : siloBotMeasure D H ≤ μ)
    (hi : ∀ᵐ x ∂volume.restrict Ω, x 2 < H)
    (ho : ∀ᵐ x ∂μ, x 2 ≤ H)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (hR : 0 ≤ R) (hdom : ∀ p ∈ D, vec2Norm p ≤ R)
    (hD : MeasurableSet D) (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) :
    |bottomMoment D H t| ≤ min μb (Real.tan φ) * R * bottomForce D H t := by
  exact floor_moment_abs_le (le_min hb (tan_pos_of_mem_Ioo hφ).le) hR hdom
    (effective_floor h hφ hface hi ho hMC hfr) (h.flat_vertical hface) (h.flat_moment hface) hD

theorem silo_moment (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ b t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hH : 0 < H)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H), InMohrCoulombZero φ (σ x))
    (hR : 0 ≤ R) (hdom : ∀ p ∈ D, vec2Norm p ≤ R)
    (hD : MeasurableSet D) (hb : 0 ≤ μb)
    (hfr : ∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) :
    |bottomMoment D H t| ≤ min μb (Real.tan φ) * R * bottomForce D H t := by
  refine effective_moment h hφ (Measure.le_add_right (Measure.le_add_left le_rfl))
    ?_ ?_ hMC hR hdom hD hb hfr
  · exact (ae_restrict_iff (isOpen_lt (continuous_apply 2) continuous_const).measurableSet).mpr
      (ae_of_all _ fun _ hx => hx.2.2)
  · have hm : MeasurableSet {x : Vec3 | x 2 ≤ H} :=
      (isClosed_le (continuous_apply 2) continuous_const).measurableSet
    rw [siloBoundaryMeasure, ae_add_measure_iff, ae_add_measure_iff, siloTopMeasure,
      siloBotMeasure, siloWallMeasure, ae_map_iff (measurable_mkVec3_const 0).aemeasurable hm,
      ae_map_iff (measurable_mkVec3_const H).aemeasurable hm,
      ae_map_iff measurable_mkVec3_prod.aemeasurable hm]
    refine ⟨⟨ae_of_all _ (fun _ => hH.le), ae_of_all _ (fun _ => le_rfl)⟩, ?_⟩
    exact Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx => hx.2.le)


abbrev wallArea (ν : Measure Vec2) (H : ℝ) :=
  ν.prod (volume.restrict (Ioo (0 : ℝ) H))

/-- A countable smooth chart cover of the lateral wall, modulo perimeter × depth
null sets. The covering condition involves geometry only. -/
def WallCharts (D : Set Vec2) (ν : Measure Vec2) (H : ℝ) (n : Vec2 → Vec2) : Prop :=
  ∃ C : ℕ → SupportingChart (siloDomain D H) (siloBoundaryMeasure D ν H),
    ∀ᵐ pz ∂wallArea ν H, ∃ i,
      let x := mkVec3 pz.1 pz.2
      (C i).s x = 0 ∧ 0 < (C i).w x ∧ (C i).n x = horizVec3 (n pz.1)

def wallPressure (n : Vec2 → Vec2) (t : Vec3 → Vec3) (pz : Vec2 × ℝ) : ℝ :=
  dotProduct (n pz.1) (horiz (t (mkVec3 pz.1 pz.2)))

def wallLateral (n : Vec2 → Vec2) (t : Vec3 → Vec3) (pz : Vec2 × ℝ) : ℝ :=
  dotProduct (horizTangent (n pz.1)) (horiz (t (mkVec3 pz.1 pz.2)))

def wallShear (n : Vec2 → Vec2) (t : Vec3 → Vec3) (pz : Vec2 × ℝ) : ℝ :=
  Real.sqrt ((t (mkVec3 pz.1 pz.2) 2) ^ 2 + wallLateral n t pz ^ 2)

private theorem wall_components {u : Vec2} {v : Vec3} (hu : vec2NormSq u = 1)
    (ht : ConeTrace φ (horizVec3 u) v) :
    0 ≤ dotProduct u (horiz v) ∧
    Real.sqrt (v 2 ^ 2 + dotProduct (horizTangent u) (horiz v) ^ 2) ≤
      dotProduct u (horiz v) * Real.tan φ := by
  have he : dotProduct (horizVec3 u) v = dotProduct u (horiz v) := by
    simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, horizVec3, horiz]
  unfold ConeTrace at ht
  rw [he] at ht
  refine ⟨ht.1, le_trans (le_of_eq ?_) ht.2⟩
  unfold vec3Norm
  congr 1
  simp [vec2NormSq, vec3NormSq, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    horizVec3, horiz, horizTangent] at hu ⊢
  linear_combination ((v 0)^2 + (v 1)^2 - (u 0 * v 0 + u 1 * v 1)^2) * hu

/-- The bulk cone caps wall friction even for weak boundary traces. -/
theorem trace_silo_wall (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ b t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H), InMohrCoulombZero φ (σ x))
    (hcharts : WallCharts D ν H n) :
    ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz ∧
      wallShear n t pz ≤ wallPressure n t pz * Real.tan φ := by
  let _ := h.finite
  obtain ⟨C,hc⟩ := hcharts
  have hall : ∀ᵐ x ∂siloBoundaryMeasure D ν H, ∀ i, (C i).s x = 0 → 0 < (C i).w x →
      ConeTrace φ ((C i).n x) (t x) :=
    ae_all_iff.mpr fun i => trace_on_chart (C i) hφ h.gg h.tests hMC
  have hm := ae_of_ae_map (μ := wallArea ν H) measurable_mkVec3_prod.aemeasurable
    (ae_add_measure_iff.mp hall).2
  filter_upwards [hm, hc] with pz hp hc'
  obtain ⟨i,hs,hw,hn⟩ := hc'
  have hunit := (C i).unit _ hw
  have he := hp i hs hw
  rw [hn] at hunit he
  have hu : vec2NormSq (n pz.1) = 1 := by
    simpa [vec2NormSq, vec3NormSq, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      horizVec3] using hunit
  exact ⟨hu, wall_components hu he⟩

end GranularArching
