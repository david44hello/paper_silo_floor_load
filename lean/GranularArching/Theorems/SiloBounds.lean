-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloTrace

/-! # Effective wall and floor bounds from the weak silo balance -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {D : Set Vec2} {ν : Measure Vec2} {n : Vec2 → Vec2}
    {σ : Vec3 → Mat3} {t : Vec3 → Vec3} {φ H R ρ g μw μb U L μe : ℝ}

/-- The moment estimate and its pure-load consequence in Theorems 2A and 5A.
For a general wall assume the full Coulomb law. For a smooth chimney
with no lateral shear, derive compression by boundary transmission. -/
theorem mobilized_column
    (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ (fun _ => (ρ*g) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hH : 0 < H) (hw : 0 < μw)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H), InMohrCoulombZero φ (σ x))
    (hD : MeasurableSet D) (hpos : 0 < volume.real D) (hfin : volume D ≠ ⊤)
    (hR : 0 ≤ R) (hdom : ∀ p ∈ D, vec2Norm p ≤ R)
    (hflux : PlanarFlux D ν n) (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hwall : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
        0 ≤ wallPressure n t pz ∧ wallShear n t pz ≤ μw * wallPressure n t pz) ∨
      (WallCharts D ν H n ∧ ∀ᵐ pz ∂wallArea ν H, wallLateral n t pz = 0))
    (hmob : ∀ᵐ pz ∂wallArea ν H, t (mkVec3 pz.1 pz.2) 2 = μw * wallPressure n t pz)
    (hM : topMoment D t = 0) :
    let L := μw / U
    let β := 2 * L * K_minus φ (L * R)
    let Q := topSurcharge D t * Real.exp (-β * H) + ρ * g * volume.real D * expQuot β H
    0 < U ∧ bottomForce D H t - L * bottomMoment D H t ≤ Q ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      L * R * min μb (Real.tan φ) < 1 →
      bottomForce D H t ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q := by
  intro L β Q
  have hU := support_bound_pos hpos hflux hu
  have h1 := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_eZ β univ))
  have h2 := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_horiz L β univ))
  have hp : ∀ᵐ pz ∂wallArea ν H, dotProduct pz.1 (n pz.1) ≤ U :=
    Measure.quasiMeasurePreserving_fst.ae hu
  have hm : bottomForce D H t - L * bottomMoment D H t ≤ Q := by
    rcases hwall with hw' | ⟨hc,hl⟩
    · refine theorem_2A_mobilized_envelope (nWall := n) hH hφ hw hU hR hD hfin hdom
        h.gg hMC ?_ hM h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
      filter_upwards [hw',hmob,hp] with pz ha hb hd using ⟨ha.1,ha.2.1,ha.2.2,hb,hd⟩
    · refine theorem_5A_trapdoor_chimney_ceiling (nWall := n) hH hφ hw hU hR hD hfin hdom
        h.gg hMC ?_ hM h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
      filter_upwards [trace_silo_wall h hφ hMC hc,hmob,hl,hp] with pz ha hb he hd
        using ⟨ha.1,ha.2.1,hb,he,hd⟩
  refine ⟨hU,hm,?_⟩
  intro μb hb hf hsub
  exact theorem_2A_rough_envelope (div_pos hw hU).le hsub hm
    (silo_moment h hφ hH hMC hR hdom hD hb hf)

/-- The two-sided virial estimates, including both frictional-floor corollaries.
On smooth wall charts the effective coefficient is valid even when the
raw coefficient violates the corner or spectral condition. -/
theorem silo_two_sided
    (h : Body (siloDomain D H) (siloBoundaryMeasure D ν H) σ (fun _ => (ρ*g) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hH : 0 < H) (hρg : 0 ≤ ρ * g) (hw : 0 ≤ μw)
    (hMC : ∀ᵐ x ∂volume.restrict (siloDomain D H), InMohrCoulombZero φ (σ x))
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hR : 0 ≤ R) (hdom : ∀ p ∈ D, vec2Norm p ≤ R)
    (he : (μe = μw ∧ (∀ᵐ pz ∂wallArea ν H,
        vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz)) ∨
        (μe = min μw (Real.tan φ) ∧ WallCharts D ν H n))
    (hfr : ∀ᵐ pz ∂wallArea ν H, wallShear n t pz ≤ μw * wallPressure n t pz)
    (hcorner : ∀ᵐ p ∂ν, let r := dotProduct p (n p)
                        let q := dotProduct p (horizTangent (n p))
                        μe * |q| < r ∧ μe / Real.sqrt (r ^ 2 - μe ^ 2 * q ^ 2) ≤ L)
    (hL : 0 ≤ L) (het : L * R < 1 / Real.tan φ)
    (hM : topMoment D t = 0) :
    let α := 2 * L * K_plus φ (L * R)
    let lower := topSurcharge D t * Real.exp (-α * H) + ρ * g * volume.real D * expQuot α H
    let upper := topSurcharge D t * Real.exp (α * H) + ρ * g * volume.real D * expQuotPos α H
    lower ≤ bottomForce D H t - L * bottomMoment D H t ∧
    bottomForce D H t + L * bottomMoment D H t ≤ upper ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      let eff := min μb (Real.tan φ)
      (1 / (1 + L * R * eff)) * lower ≤ bottomForce D H t ∧
      bottomForce D H t ≤ (1 / (1 - L * R * eff)) * upper := by
  intro α lower upper
  have he0 : 0 ≤ μe := by
    rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hw
    · exact le_min hw (tan_pos_of_mem_Ioo hφ).le
  have wall : ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz ∧
      wallShear n t pz ≤ μe * wallPressure n t pz := by
    rcases he with ⟨he',ha⟩ | ⟨he',hc⟩
    · rw [he']
      filter_upwards [ha,hfr] with pz hp hs using ⟨hp.1,hp.2,hs⟩
    · filter_upwards [trace_silo_wall h hφ hMC hc,hfr] with pz hp hs
      refine ⟨hp.1,hp.2.1,?_⟩
      rw [he', min_def]
      split
      · exact hs
      · rw [mul_comm]; exact hp.2.2
  have corner := (Measure.quasiMeasurePreserving_fst
    (ν := volume.restrict (Ioo (0 : ℝ) H))).ae hcorner
  have h1 := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_eZ α univ))
  have h2 := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_horiz L α univ))
  have h3 := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_eZ (-α) univ))
  have h4 := h.tests _ (contDiffOn_univ.mp (contDiffOn_exp_horiz L (-α) univ))
  have hlo : lower ≤ bottomForce D H t - L * bottomMoment D H t := by
    refine theorem_1A_virial_floor (nWall := n) hH hρg hφ he0 hL hR het hD hfin hdom
      h.gg hMC ?_ hM h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    filter_upwards [wall,corner] with pz ha hb using ⟨ha.1,ha.2.1,ha.2.2,hb⟩
  have hup : bottomForce D H t + L * bottomMoment D H t ≤ upper := by
    refine theorem_2B_reverse_janssen (nWall := n) hH hφ he0 hL hR het hD hfin hdom
      h.gg hMC ?_ hM h3.1 h3.2.1 h3.2.2 h4.1 h4.2.1 h4.2.2
    filter_upwards [wall,corner] with pz ha hb using ⟨ha.1,ha.2.1,ha.2.2,hb⟩
  refine ⟨hlo,hup,?_⟩
  intro μb hb hf eff
  have hm := silo_moment h hφ hH hMC hR hdom hD hb hf
  refine ⟨theorem_1A_rough_floor hL hR (le_min hb (tan_pos_of_mem_Ioo hφ).le) hlo hm, ?_⟩
  have hsub : L * R * eff < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hL hR))
      ((lt_div_iff₀ (tan_pos_of_mem_Ioo hφ)).mp het)
  rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hsub)]
  have hm' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hm) hL
  dsimp [eff]
  linarith

end GranularArching
