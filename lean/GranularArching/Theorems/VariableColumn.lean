-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.VariableSilo
public import GranularArching.Theorems.Continuum
public import GranularArching.Theorems.SiloTrace
public import GranularArching.Theorems.ThresholdCases

/-!
# Heterogeneous columns with weak boundary tractions

The local friction angle `θ` is bounded above by `φ` in the volume. This
uniform angle controls both boundary traces. The wall coefficient `μ` and
the density `ρ` enter the comparisons on the wall and in the volume,
respectively. Each load bound uses just one extremum of the density.

For an H(div) normal traction, use `HDivTraction.body` with the decomposition
of the surface measure into the two horizontal faces and the wall.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {D : Set Vec2} {ν : Measure Vec2} {n : Vec2 → Vec2}
    {σ : Vec3 → Mat3} {t : Vec3 → Vec3} {ρ θ μ : Vec3 → ℝ}
    {φ H R g ρmin ρmax μmin μmax μe U L : ℝ}

/-- Bounded support and componentwise integrability suffice for both exponential
tests, including signed and vanishing rates. -/
theorem Body.siloExpIntegrable
    (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ (fun x => (ρ x * g) • eZ) t)
    (L a : ℝ) : SiloExpIntegrable D ν H g ρ σ t L a := by
  have hz := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_eZ a univ))
  have hh := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_horiz L a univ))
  exact ⟨hz.1, hz.2.1, hh.2.1, hz.2.2, hh.2.2⟩

/-- The floor contributes its full planar measure to the finite boundary. -/
theorem Body.silo_area_ne_top {b : Vec3 → Vec3}
    (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ b t) :
    volume D ≠ ⊤ := by
  let _ := h.finite
  have hface : siloBotMeasure D H ≤ siloBoundaryMeasure D ν H :=
    Measure.le_add_right (Measure.le_add_left le_rfl)
  have hf := (hface univ).trans_lt (measure_lt_top _ _)
  rw [siloBotMeasure, Measure.map_apply (measurable_mkVec3_const H) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hf
  exact hf.ne

/-- The full local wall shear is bounded by the smaller of the wall coefficient
and the bulk cap. The angle bound is an interior hypothesis only. -/
theorem effective_variable_wall {b : Vec3 → Vec3}
    (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ b t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H), InMohrCoulombZero φ (σ x))
    (hwall : PlanarDefiningFunctions D ν n)
    (hfr : ∀ᵐ pz ∂wallArea ν H,
      wallShear n t pz ≤ μ (mkVec3 pz.1 pz.2) * wallPressure n t pz) :
    ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz ∧
      wallShear n t pz ≤ min (μ (mkVec3 pz.1 pz.2)) (Real.tan φ) * wallPressure n t pz := by
  filter_upwards [trace_silo_wall h hφ hMC (WallCharts.of_planar hwall H), hfr]
    with pz ⟨hn, hp, hcap⟩ hf
  refine ⟨hn, hp, ?_⟩
  rw [min_def]
  split
  · exact hf
  · exact hcap.trans_eq (mul_comm _ _)

variable (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ (fun x => (ρ x * g) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H),
      0 < θ x ∧ θ x ≤ φ ∧ InMohrCoulombZero (θ x) (σ x))
    (hH : 0 < H) (hg : 0 ≤ g) (hD : MeasurableSet D)
    (hdom : ∀ p ∈ D, vec2Norm p ≤ R)

/-! ## Theorem 5C (i) and (ii) -/

section ArbitraryShear

variable (hμ : ∀ᵐ pz ∂wallArea ν H, μ (mkVec3 pz.1 pz.2) ∈ Icc 0 μmax)
    (hfr : ∀ᵐ pz ∂wallArea ν H,
      wallShear n t pz ≤ μ (mkVec3 pz.1 pz.2) * wallPressure n t pz)
    (he : (μe = min μmax (Real.tan φ) ∧ PlanarDefiningFunctions D ν n) ∨
      (μe = μmax ∧ ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz))
    (hcorner : ∀ᵐ p ∂ν, let r := dotProduct p (n p)
                        let q := dotProduct p (horizTangent (n p))
                        μe * |q| < r ∧ μe / Real.sqrt (r ^ 2 - μe ^ 2 * q ^ 2) ≤ L)

include h hφ hMC hμ hfr he hcorner

/-- On smooth arcs the corner test uses the capped upper bound. On a general
wall one can instead supply the normal and compression laws and use the raw
upper bound. Neither branch needs constancy of the wall coefficient. -/
theorem variable_column_wall :
    SiloWallConeBound ν H n t (fun x => min (μ x) μe) μe L := by
  have hc := (Measure.quasiMeasurePreserving_fst
    (ν := volume.restrict (Ioo (0 : ℝ) H))).ae hcorner
  rcases he with ⟨rfl, hd⟩ | ⟨rfl, hw⟩
  · have hw := effective_variable_wall h hφ (YieldField.of_variable hφ hMC).zero hd hfr
    filter_upwards [hw, hμ, hc] with pz ⟨hn, hp, hs⟩ ⟨hm, hu⟩ hq
    refine ⟨hn, hp, le_min hm (le_min (hm.trans hu) (tan_pos_of_mem_Ioo hφ).le),
      min_le_right _ _, ?_, hq⟩
    rw [← min_assoc, min_eq_left hu]
    exact hs
  · filter_upwards [hw, hμ, hfr, hc] with pz ⟨hn, hp⟩ ⟨hm, hu⟩ hs hq
    refine ⟨hn, hp, le_min hm (hm.trans hu), min_le_right _ _, ?_, hq⟩
    rw [min_eq_left hu]
    exact hs

variable (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hη : L * R < 1 / Real.tan φ) (hM : topMoment D t = 0)

include hH hg hD hR hdom hL hη hM

/-- Theorem 1A for a heterogeneous column. Only a lower density bound enters,
and the floor law is needed solely for the pure load inequality. -/
theorem theorem_5C_column_floor
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρmin ≤ ρ x) :
    let α := 2 * L * K_plus φ (L * R)
    let Q := topSurcharge D t * Real.exp (-α * H) + ρmin * g * volume.real D * expQuot α H
    Q ≤ bottomForce D H t - L * bottomMoment D H t ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      (1 / (1 + L * R * min μb (Real.tan φ))) * Q ≤ bottomForce D H t := by
  intro α Q
  have hw := variable_column_wall h hφ hMC hμ hfr he hcorner
  have hlo := theorem_5C_silo_virial_floor hH hg hφ hL hR hη hD h.silo_area_ne_top hdom
    h.gg hρ hMC hw hM (h.siloExpIntegrable L α)
  refine ⟨hlo, ?_⟩
  intro μb hb hf
  have hm := silo_moment h hφ hH (YieldField.of_variable hφ hMC).zero hR hdom hD hb hf
  exact theorem_1A_rough_floor hL hR (le_min hb (tan_pos_of_mem_Ioo hφ).le) hlo hm

/-- Theorem 2B for a heterogeneous column. The spectral condition makes the
rough-floor denominator positive for every nonnegative floor coefficient. -/
theorem theorem_5C_column_reverse
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρ x ≤ ρmax) :
    let α := 2 * L * K_plus φ (L * R)
    let Q := topSurcharge D t * Real.exp (α * H) + ρmax * g * volume.real D * expQuotPos α H
    bottomForce D H t + L * bottomMoment D H t ≤ Q ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      bottomForce D H t ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q := by
  intro α Q
  have hw := variable_column_wall h hφ hMC hμ hfr he hcorner
  have hup := theorem_5C_silo_reverse_janssen hH hg hφ hL hR hη hD h.silo_area_ne_top hdom
    h.gg hρ hMC hw hM (h.siloExpIntegrable (-L) (-α))
  refine ⟨hup, ?_⟩
  intro μb hb hf
  have hm := silo_moment h hφ hH (YieldField.of_variable hφ hMC).zero hR hdom hD hb hf
  have hsub : L * R * min μb (Real.tan φ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hL hR))
      ((lt_div_iff₀ (tan_pos_of_mem_Ioo hφ)).mp hη)
  exact theorem_5C_silo_reverse_rough hL hsub hup hm

end ArbitraryShear

/-! ## Theorem 5C (iii) -/

section Mobilized

variable (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρ x ≤ ρmax)
    (hmob : ∀ᵐ pz ∂wallArea ν H,
      t (mkVec3 pz.1 pz.2) 2 = μ (mkVec3 pz.1 pz.2) * wallPressure n t pz)

include h hH hg hD hdom hρ hmob

/-- The linear ceiling at zero lower mobilization needs no support bound,
top moment, lateral shear law or floor condition. Compression can be given
directly or obtained on smooth walls using `YieldField.of_variable`. -/
theorem theorem_5C_column_mobilized_zero
    (hμ : ∀ᵐ pz ∂wallArea ν H, 0 ≤ μ (mkVec3 pz.1 pz.2))
    (hwall : (PlanarDefiningFunctions D ν n ∧
        ∃ ψ : ℝ, (0 < ψ ∧ ψ < Real.pi / 2) ∧ YieldField (siloDomain D H) σ ψ 0) ∨
      (∀ᵐ pz ∂wallArea ν H, 0 ≤ wallPressure n t pz)) :
    bottomForce D H t ≤ topSurcharge D t + ρmax * g * volume.real D * H := by
  have hp : ∀ᵐ pz ∂wallArea ν H, 0 ≤ wallPressure n t pz := by
    rcases hwall with ⟨hd, ψ, hψ, hy⟩ | hw
    · exact (trace_silo_wall h hψ hy.zero (WallCharts.of_planar hd H)).mono fun _ hx => hx.2.1
    · exact hw
  refine theorem_5C_silo_mobilized_zero (nWall := n) (μ := μ) hH hg hD h.silo_area_ne_top
    hdom h.gg hρ ?_ ?_ (h.traction 2)
  · filter_upwards [hp, hμ, hmob] with pz hw hm hz using ⟨hw, hm, hz⟩
  · simpa [eZ] using h.force 2

include hφ hMC

/-- Theorem 2A and the shear chimney of Theorem 5A. At full mobilization
one may use either the local Coulomb law or zero lateral traction. The
support function itself can change sign along the perimeter. -/
theorem theorem_5C_column_mobilized
    (hpos : 0 < volume.real D) (hflux : PlanarFlux D ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hwall : PlanarDefiningFunctions D ν n ∨
      ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz)
    (hmin : 0 ≤ μmin) (hμ : ∀ᵐ pz ∂wallArea ν H, μmin ≤ μ (mkVec3 pz.1 pz.2))
    (hshear : (∀ᵐ pz ∂wallArea ν H,
        wallShear n t pz ≤ μ (mkVec3 pz.1 pz.2) * wallPressure n t pz) ∨
      (∀ᵐ pz ∂wallArea ν H, wallLateral n t pz = 0))
    (hM : topMoment D t = 0) :
    let L := μmin / U
    let β := 2 * L * K_minus φ (L * R)
    let Q := topSurcharge D t * Real.exp (-β * H) + ρmax * g * volume.real D * expQuot β H
    0 < U ∧ bottomForce D H t - L * bottomMoment D H t ≤ Q ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      L * R * min μb (Real.tan φ) < 1 →
      bottomForce D H t ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q := by
  intro L β Q
  have hU := support_bound_pos hpos hflux hu
  have hne : D.Nonempty := ne_empty_iff_nonempty.mp fun he => by simp [he] at hpos
  obtain ⟨p, hp⟩ := hne
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans (hdom p hp)
  have hs : ∀ᵐ pz ∂wallArea ν H, dotProduct pz.1 (n pz.1) ≤ U :=
    Measure.quasiMeasurePreserving_fst.ae hu
  have hy := (YieldField.of_variable hφ hMC).zero
  have hw : ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz := by
    rcases hwall with hd | hw
    · exact (trace_silo_wall h hφ hy (WallCharts.of_planar hd H)).mono fun _ hx => ⟨hx.1, hx.2.1⟩
    · exact hw
  have hi := h.siloExpIntegrable L β
  have hup : bottomForce D H t - L * bottomMoment D H t ≤ Q := by
    rcases hshear with hf | hl
    · refine theorem_5C_silo_mobilized_envelope (nWall := n) (μ := μ) hH hg hφ hmin hU hR
        hD h.silo_area_ne_top hdom h.gg hρ hMC ?_ hM hi
      filter_upwards [hw, hμ, hf, hmob, hs] with pz ⟨hn, hc⟩ hm hfr hmz hu'
        using ⟨hn, hc, hm, hfr, hmz, hu'⟩
    · refine theorem_5C_trapdoor_chimney_ceiling (nWall := n) (μmob := μ) hH hg hφ hmin hU hR
        hD h.silo_area_ne_top hdom h.gg hρ hMC ?_ hM hi
      filter_upwards [hw, hμ, hmob, hl, hs] with pz ⟨hn, hc⟩ hm hmz hlat hu'
        using ⟨hn, hc, hm, hmz, hlat, hu'⟩
  refine ⟨hU, hup, ?_⟩
  intro μb hb hf hsub
  exact theorem_2A_rough_envelope (div_nonneg hmin hU.le) hsub hup
    (silo_moment h hφ hH hy hR hdom hD hb hf)

end Mobilized

/-- The rough-floor ceiling tends to the same linear bound from positive
mobilization. Here `Q₀` is the surcharge and `W` the upper weight per unit
height. The denominator is positive for all sufficiently small lower bounds. -/
theorem theorem_5C_column_mobilized_limit (R H μb Q₀ W : ℝ)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hpos : 0 < volume.real D) (hflux : PlanarFlux D ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U) :
    (∀ᶠ m : ℝ in 𝓝[>] 0, m / U * R * min μb (Real.tan φ) < 1) ∧
    Tendsto (fun m : ℝ =>
      let L := m / U
      let β := 2 * L * K_minus φ (L * R)
      (1 / (1 - L * R * min μb (Real.tan φ))) *
        (Q₀ * Real.exp (-β * H) + W * expQuot β H)) (𝓝[>] 0) (𝓝 (Q₀ + W * H)) := by
  have hU := support_bound_pos hpos hflux hu
  have hi : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun m : ℝ => m / U) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.div_const U
  have he : Tendsto (fun m : ℝ => m / U * R * min μb (Real.tan φ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hL.mul_const R).mul_const (min μb (Real.tan φ))
  have hr : Tendsto (fun m : ℝ => 2 * (m / U) * K_minus φ (m / U * R)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hL.const_mul 2).mul (theorem_2A_K_minus_limit R hφ hU)
  have hq := ((continuous_expQuot_rate H).tendsto 0).comp hr
  have hx := (Real.continuous_exp.tendsto _).comp (hr.neg.mul_const H)
  have hp := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub he) (by norm_num)
  refine ⟨he.eventually (gt_mem_nhds zero_lt_one), ?_⟩
  simpa [Function.comp_def, show expQuot 0 H = H by simp [expQuot]] using
    hp.mul ((hx.const_mul Q₀).add (hq.const_mul W))

end GranularArching
