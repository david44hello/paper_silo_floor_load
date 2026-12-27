-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SharedFace

/-! # The weak traction on circular silos, conical hoppers and mounds -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {H φ R ρ g Z0 α δw : ℝ} {σ : Vec3 → Mat3} {t : Vec3 → Vec3}
    {μWall : Measure Vec3}

/-- Corollary 1.2, including adhesion, with the unshifted stress and traction. -/
theorem continuum_cohesive
    {R H ρ g φ μw c cw : ℝ} {σ : Vec3 → Mat3} {t_n : Vec3 → Vec3}
    (hR : 0 < R) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (_hc : 0 ≤ c) (_hcw : 0 ≤ cw) (hμ : 0 < μw) (hsub : μw < 1 / Real.tan φ)
    (h : HDivTraction (siloDomain (disk2 R) H) σ (fun _ => (ρ * g) • eZ) t_n)
    (hs : boundaryArea (siloDomain (disk2 R) H) =
      siloBoundaryMeasure (disk2 R) (circlePerimeterMeasure R) H)
    (hy : YieldField (siloDomain (disk2 R) H) σ φ c)
    (hWall : CircularWallCoulomb R H μw cw t_n)
    (hM0 : topMoment (disk2 R) t_n = 0) :
    let K := K_plus φ μw
    let α := 2 * (μw / R) * K
    bottomForce (disk2 R) H t_n - (μw / R) * bottomMoment (disk2 R) H t_n ≥
      topSurcharge (disk2 R) t_n * Real.exp (-α * H) +
      ρ * g * (Real.pi * R ^ 2) * expQuot α H -
      (Real.pi * R ^ 2) * (1 - Real.exp (-α * H)) *
        ((c / Real.tan φ) * (1 - 1 / K) + cw / (μw * K)) := by
  have hb := h.body hs
  exact corollary_1_2_cohesive_silo hR hH hφ _hc _hcw hμ hsub hb.gg hy.mc hWall hM0
    hb.stress hb.traction

/-- Theorem 3(1), including elimination of the outlet moment. -/
theorem continuum_hopper_lower
    (h : HDivTraction (hopperDomain Z0 H α) σ (fun _ => (ρ * g) • eZ) t)
    (hs : boundaryArea (hopperDomain Z0 H α) = hopperBoundaryMeasure Z0 H α μWall)
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hμh : muHop α δw < 1 / Real.tan φ)
    (hy : YieldField (hopperDomain Z0 H α) σ φ 0)
    (hWall : ∀ᵐ x ∂μWall, x 2 ≤ H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hCoulomb : ∀ᵐ x ∂μWall,
      0 ≤ dotProduct (hopperWallNormal α x) (t x) ∧
      Real.sqrt (dotProduct (hopperWallTangent α x) (t x) ^ 2 +
        dotProduct (hopperWallAzimuth x) (t x) ^ 2) ≤
        Real.tan δw * dotProduct (hopperWallNormal α x) (t x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t = 0) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let m := mHopPlus φ α δw
    let rhs := (R1 / R0) ^ m * topSurcharge (disk2 R0) t +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)
    bottomForce (disk2 R1) H t - (muHop α δw / R1) * bottomMoment (disk2 R1) H t ≥ rhs ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict (disk2 R1),
        vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      bottomForce (disk2 R1) H t ≥ (1 + muHop α δw * min μb (Real.tan φ))⁻¹ * rhs := by
  intro R0 R1 m rhs
  have hb := h.body hs
  have hw := hWall.mono fun _ hx => hx.1
  have hV := hb.hopper_tests hH hHZ hw (contDiffOn_hopper_eZ Z0 m)
  have hR := hb.hopper_tests hH hHZ hw
    (contDiffOn_hopper_horiz Z0 (muHop α δw / Real.tan α) m)
  refine ⟨?_,fun _ hf hfr => theorem_3_1_hopper_rough_lower hb hH hHZ hφ hα hδ hsum
    hμh hy.zero hWall hCoulomb hM0 hf hfr⟩
  refine theorem_3_1_hopper_lower_coulomb hH hHZ hφ hα hδ hsum hμh hb.gg hy.zero ?_ hM0
    hV.1 hV.2.1 hV.2.2 hR.1 hR.2.1 hR.2.2
  filter_upwards [hWall, hCoulomb] with x hx hc
  have hz := hx.1.trans_lt hHZ
  have hr : 0 < vec2Norm (horiz x) := by
    rw [hx.2]
    exact mul_pos (sub_pos.mpr hz) (tan_pos_of_mem_Ioo hα)
  exact ⟨hz, hx.2, (hopperWallCoulomb_iff α δw hr (t x)).mpr hc⟩

/-- Theorem 3(2), including elimination of the outlet moment. -/
theorem continuum_hopper_upper
    (h : HDivTraction (hopperDomain Z0 H α) σ (fun _ => (ρ * g) • eZ) t)
    (hs : boundaryArea (hopperDomain Z0 H α) = hopperBoundaryMeasure Z0 H α μWall)
    (hH : 0 < H) (hHZ : H < Z0)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ : 0 ≤ δw) (hsum : α + δw < Real.pi / 2)
    (hsec : 1 / Real.cos α < 2 / Real.sin φ - 1)
    (hy : YieldField (hopperDomain Z0 H α) σ φ 0)
    (hWall : ∀ᵐ x ∂μWall, x 2 ≤ H ∧ vec2Norm (horiz x) = hopperRadius Z0 α (x 2))
    (hmob : ∀ᵐ x ∂μWall, dotProduct (hopperWallTangent α x) (t x) =
      Real.tan δw * dotProduct (hopperWallNormal α x) (t x))
    (hM0 : topMoment (disk2 (hopperRadius Z0 α 0)) t = 0) :
    let R0 := hopperRadius Z0 α 0
    let R1 := hopperRadius Z0 α H
    let m := mHopMinus φ α δw
    let rhs := (R1 / R0) ^ m * topSurcharge (disk2 R0) t +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)
    bottomForce (disk2 R1) H t - (muHop α δw / R1) * bottomMoment (disk2 R1) H t ≤ rhs ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict (disk2 R1),
        vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      muHop α δw * min μb (Real.tan φ) < 1 →
      bottomForce (disk2 R1) H t ≤ (1 - muHop α δw * min μb (Real.tan φ))⁻¹ * rhs := by
  intro R0 R1 m rhs
  have hb := h.body hs
  have hw := hWall.mono fun _ hx => hx.1
  have hV := hb.hopper_tests hH hHZ hw (contDiffOn_hopper_eZ Z0 m)
  have hR := hb.hopper_tests hH hHZ hw
    (contDiffOn_hopper_horiz Z0 (muHop α δw / Real.tan α) m)
  refine ⟨?_,fun _ hf hfr => theorem_3_2_hopper_rough_upper hb hH hHZ hφ hα hδ hsum
    hsec hy.zero hWall hmob hM0 hf hfr⟩
  refine theorem_3_2_hopper_upper_mobilized hH hHZ hφ hα hδ hsum hsec hb.gg hy.zero ?_ hM0
    hV.1 hV.2.1 hV.2.2 hR.1 hR.2.1 hR.2.2
  filter_upwards [hWall, hmob] with x hx hm using ⟨hx.1.trans_lt hHZ, hx.2, hm⟩

variable {B : Set Vec2} {height : Vec2 → ℝ} {ν : Measure Vec3} {ρg : Vec3 → ℝ}

/-- Theorem 4(2–3) on the actual mound, with density-weighted moments.
The body need only have positive weight. The contact sign is derived. -/
theorem continuum_mound
    (h : HDivTraction (moundDomain B height) σ (fun x => (-(ρg x)) • eZ) t)
    (hs : boundaryArea (moundDomain B height) = moundBaseMeasure B + ν)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in (moundDomain B height), ρg x) (hB : MeasurableSet B)
    (hR0 : 0 < R) (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hρ : ∀ᵐ x ∂volume.restrict (moundDomain B height), 0 ≤ ρg x)
    (hy : YieldField (moundDomain B height) σ φ 0)
    (hfree : ∀ᵐ x ∂ν, t x = 0) :
    let W := ∫ x in (moundDomain B height), ρg x
    let I := (∫ x in (moundDomain B height), vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in (moundDomain B height), x 2 ^ 2 * ρg x) / W
    let P := (∫ p in B, vec2NormSq p * (-(t (mkVec3 p 0) 2))) / W
    let Z := (∫ x in (moundDomain B height), x 2 * ρg x) / W
    let cap := min (R ^ 2) (I + 2 * K_p φ * J)
    I + 2 * K_a φ * J ≤ P ∧ P ≤ cap ∧ I < P ∧
    ∀ μbase : ℝ, (∀ᵐ p ∂volume.restrict B,
      vec2Norm (horiz (t (mkVec3 p 0))) ≤ μbase * -(t (mkVec3 p 0) 2)) →
      0 < 2 * K_a φ * Z / Real.sqrt cap ∧ 2 * K_a φ * Z / Real.sqrt cap ≤ μbase := by
  have hz : ∀ᵐ x ∂volume.restrict (moundDomain B height), 0 < x 2 :=
    ae_restrict_of_forall_mem h.openSet.measurableSet fun _ hx => hx.2.1
  have hcl : closure (moundDomain B height) ⊆ {x : Vec3 | 0 ≤ x 2} :=
    closure_minimal (fun _ hx => hx.2.1.le) (isClosed_le continuous_const (continuous_apply 2))
  have hbd := (boundaryArea_supported _).mono
    (fun _ hx => hcl (frontier_subset_closure hx))
  rw [hs] at hbd
  exact mound_cohesionless (h.body hs) hφ hW hB hR0 hR hz
    (ae_add_measure_iff.mp hbd).2 hρ hy.zero hfree


/-- Proposition 2.1, including cohesion. The patch is described by the ordinary
local C² strict-sublevel condition, with a.e. agreement of exterior normals.
All analytic data are on the original body. -/
theorem continuum_boundary {Ω S : Set Vec3} {c : ℝ} {n b : Vec3 → Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (g : FluxGeometry Ω n) (h : HDivTraction Ω σ b t) (hy : YieldField Ω σ φ c)
    (hloc : ∀ᵐ x ∂(boundaryArea Ω).restrict S, ∃ U ∈ 𝓝 x, ∃ s : Vec3 → ℝ,
      ContDiffAt ℝ 2 s x ∧ levelGrad s x ≠ 0 ∧
      (∀ y ∈ U, y ∈ Ω ↔ s y < 0) ∧
      ∀ᵐ y ∂(boundaryArea Ω).restrict S, y ∈ U → levelNormal s y = n y) :
    ∀ᵐ x ∂(boundaryArea Ω).restrict S,
      -c / Real.tan φ ≤ dotProduct (n x) (t x) ∧
      vec3Norm (t x - dotProduct (n x) (t x) • n x) ≤
        dotProduct (n x) (t x) * Real.tan φ + c := by
  have hl : LocalDefiningFunctions Ω (boundaryArea Ω) ((boundaryArea Ω).restrict S) id n :=
    LocalDefiningFunctions.of_frontier
      ((boundaryArea_supported Ω).mono (fun _ hx => frontier_subset_closure hx))
      (ae_restrict_of_ae (boundaryArea_supported Ω)) hloc
  obtain ⟨C,hC⟩ := hl.chart_cover
  have hall : ∀ᵐ x ∂boundaryArea Ω, ∀ i, (C i).s x = 0 → 0 < (C i).w x → (C i).n x = n x →
      -c / Real.tan φ ≤ dotProduct (n x) (t x) ∧
      vec3Norm (t x - dotProduct (n x) (t x) • n x) ≤
        dotProduct (n x) (t x) * Real.tan φ + c :=
    ae_all_iff.mpr fun i => cohesive_patch_transmission h g (C i) hφ hy.mc
  filter_upwards [hC,ae_restrict_of_ae hall] with x hx he
  obtain ⟨i,hs,hp,hn⟩ := hx
  exact he i hs hp hn

/-- Theorem 4(2), cohesive branch. The extra truncation only requires the
unilateral sign. No positivity of a cohesive trace follows in general. -/
theorem continuum_mound_cohesive {c : ℝ}
    (h : HDivTraction (moundDomain B height) σ (fun x => (-(ρg x)) • eZ) t)
    (hs : boundaryArea (moundDomain B height) = moundBaseMeasure B + ν)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in moundDomain B height, ρg x) (hB : MeasurableSet B)
    (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hy : YieldField (moundDomain B height) σ φ c) (hfree : ∀ᵐ x ∂ν, t x = 0) :
    let A := moundDomain B height
    let W := ∫ x in A, ρg x
    let I := (∫ x in A, vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in A, x 2 ^ 2 * ρg x) / W
    let P := (∫ p in B, vec2NormSq p * (-(t (mkVec3 p 0) 2))) / W
    let Z := (∫ x in A, x 2) / W
    let lo := I + 2 * K_a φ * J - 8 * c * Real.sqrt (K_a φ) * Z
    let hi := I + 2 * K_p φ * J + 8 * c * Real.sqrt (K_p φ) * Z
    lo ≤ P ∧ P ≤ hi ∧
    ((∀ᵐ p ∂volume.restrict B, 0 ≤ -(t (mkVec3 p 0) 2)) →
      max 0 lo ≤ P ∧ P ≤ min (R ^ 2) hi) := by
  have hz : ∀ᵐ x ∂volume.restrict (moundDomain B height), 0 ≤ x 2 :=
    ae_restrict_of_forall_mem h.openSet.measurableSet fun _ hx => hx.2.1.le
  have hb := h.body hs
  have tz := hb.tests _ (contDiffOn_univ.mp (contDiffOn_z_eZ univ))
  have tz2 := hb.tests _ (contDiffOn_univ.mp (contDiffOn_half_zSq_eZ univ))
  have tr := hb.tests _ (contDiffOn_univ.mp (contDiffOn_half_rSq_eZ univ))
  have tzh := hb.tests _ (contDiffOn_univ.mp (contDiffOn_z_horiz univ))
  have th := hb.tests _ contDiff_horizVec3
  have hσh := (hb.stress 0 0).add (hb.stress 1 1)
  have hx : IntegrableOn (fun x => dotProduct (horiz x) (horizShear (σ x)))
      (moundDomain B height) volume := by
    simp [dotProduct, horiz, horizShear, Fin.sum_univ_two]
    exact (hb.volume_mul (continuous_apply 0) (hb.stress 0 2)).add
      (hb.volume_mul (continuous_apply 1) (hb.stress 1 2))
  have br := theorem_4_2_sandpile_bracket hφ hW hB hz hy.mc hfree hb.gg
    tz.1 tz.2.1 tz.2.2 tz2.1 tz2.2.1 tz2.2.2 tr.1 tr.2.1 tr.2.2
    tzh.1 tzh.2.1 tzh.2.2 th.1 th.2.1 th.2.2 (hb.volume_mul (continuous_apply 2) hσh)
    hx (hb.volume_mul (continuous_apply 2) (hb.stress 2 2))
    (hb.integrable (continuous_apply 2))
  refine ⟨br.1,br.2.1,?_⟩
  intro hn
  have hc := mound_bracket_contact hb hφ hW hB hR hz hy.mc hfree hn
  exact ⟨hc.1,hc.2.1⟩

end GranularArching
