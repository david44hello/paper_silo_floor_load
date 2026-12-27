-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Continuum
public import GranularArching.Theorems.SharedFace
public import GranularArching.Theorems.SurfaceSplit

/-! # The mobilized chimney above a trapdoor (Theorem 5A)

The prescribed normal is a single weak normal on the open prism. Its pairing
splits into the two horizontal terms and the chimney term. Only the two
horizontal faces need to be shared with an ambient body.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {A V : Set Vec3} {σ : Vec3 → Mat3} {b t t' : Vec3 → Vec3}
    {B : Set Vec2} {ν : Measure Vec2} {n : Vec2 → Vec2} {H ρ g φ μ R U : ℝ}

/-! ## Prescribing the three parts of one prism trace -/

/-- Combine outward tractions prescribed on the top, trapdoor and open wall.
Only the values on those three pieces matter for the normal functional. -/
def chimneyTraction (H : ℝ) (top bot : Vec2 → Vec3) (side : Vec2 × ℝ → Vec3)
    (x : Vec3) : Vec3 :=
  if x 2 = 0 then top (horiz x) else if x 2 = H then bot (horiz x) else side (horiz x, x 2)

variable {top bot : Vec2 → Vec3} {side : Vec2 × ℝ → Vec3}

private lemma chimney_proj (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem chimneyTraction_top (p : Vec2) :
    chimneyTraction H top bot side (mkVec3 p 0) = top p := by
  rw [chimneyTraction, ite_eq_left (show mkVec3 p 0 2 = 0 from rfl), chimney_proj]

theorem chimneyTraction_bottom (hH : 0 < H) (p : Vec2) :
    chimneyTraction H top bot side (mkVec3 p H) = bot p := by
  rw [chimneyTraction, ite_eq_right (show mkVec3 p H 2 ≠ 0 from hH.ne'),
    ite_eq_left (show mkVec3 p H 2 = H from rfl), chimney_proj]

theorem chimneyTraction_side :
    ∀ᵐ pz ∂wallArea ν H, chimneyTraction H top bot side (mkVec3 pz.1 pz.2) = side pz := by
  have hz : ∀ᵐ pz ∂wallArea ν H, pz.2 ∈ Ioo (0 : ℝ) H :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hz] with pz hp
  rw [chimneyTraction, ite_eq_right (show mkVec3 pz.1 pz.2 2 ≠ 0 from hp.1.ne'),
    ite_eq_right (show mkVec3 pz.1 pz.2 2 ≠ H from hp.2.ne), chimney_proj]
  rfl

private theorem chimney_integrable_iff (hH : 0 < H) (i : Fin 3) :
    Integrable (fun x => chimneyTraction H top bot side x i) (siloBoundaryMeasure B ν H) ↔
    IntegrableOn (fun p => top p i) B volume ∧ IntegrableOn (fun p => bot p i) B volume ∧
      Integrable (fun pz => side pz i) (wallArea ν H) := by
  have he (z : ℝ) : MeasurableEmbedding (fun p => mkVec3 p z) :=
    measurableEmbedding_graphParam (f := fun _ => z) measurable_const
  have hl : Function.LeftInverse (fun x => (horiz x, x 2))
      (fun pz : Vec2 × ℝ => mkVec3 pz.1 pz.2) := by
    intro pz
    simp only [chimney_proj]
    rfl
  have hw := measurable_mkVec3_prod.measurableEmbedding hl.injective
  rw [siloBoundaryMeasure, integrable_add_measure, integrable_add_measure, siloTopMeasure,
    siloBotMeasure, siloWallMeasure, (he 0).integrable_map_iff, (he H).integrable_map_iff,
    hw.integrable_map_iff, and_assoc]
  simp only [Function.comp_def, chimneyTraction_top, chimneyTraction_bottom hH, IntegrableOn]
  refine and_congr_right fun _ => and_congr_right fun _ => integrable_congr ?_
  filter_upwards [chimneyTraction_side (ν := ν) (H := H) (top := top) (bot := bot)
    (side := side)] with pz hp using congrFun hp i

/-- The whole-prism normal is equivalent to three L¹ densities satisfying
the summed weak pairing for every scalar lift. The area decomposition
removes the rims, so their pointwise values are immaterial. -/
theorem chimney_traction_iff (hB : IsOpen B) (hfr : volume (frontier B) = 0) (hH : 0 < H)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hbound : Bornology.IsBounded (siloDomain B H))
    (harea : IsFiniteMeasure (boundaryArea (siloDomain B H)))
    (hσ : ∀ i j, MemLp (fun x => σ x i j) 2 (volume.restrict (siloDomain B H)))
    (hb : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict (siloDomain B H))) :
    HDivTraction (siloDomain B H) σ b (chimneyTraction H top bot side) ↔
    (∀ i, IntegrableOn (fun p => top p i) B volume ∧ IntegrableOn (fun p => bot p i) B volume ∧
      Integrable (fun pz => side pz i) (wallArea ν H)) ∧
    ∀ W : Set Vec3, IsOpen W → closure (siloDomain B H) ⊆ W →
      ∀ u : Vec3 → ℝ, ContDiffOn ℝ 1 u W → ∀ i : Fin 3,
        (∫ x in siloDomain B H, u x * b x i) +
          (∫ x in siloDomain B H, dotProduct (levelGrad u x) (σ x i)) =
        (∫ p in B, u (mkVec3 p 0) * top p i) + (∫ p in B, u (mkVec3 p H) * bot p i) +
          ∫ pz, u (mkVec3 pz.1 pz.2) * side pz i ∂wallArea ν H := by
  have hs := boundaryArea_siloDomain ha hB hfr hH hw
  have ho : IsOpen (siloDomain B H) :=
    (hB.preimage (show Continuous horiz by unfold horiz; fun_prop)).inter
      (isOpen_Ioo.preimage (continuous_apply 2))
  have hi (i : Fin 3) :
      Integrable (fun x => chimneyTraction H top bot side x i) (boundaryArea (siloDomain B H)) ↔
      IntegrableOn (fun p => top p i) B volume ∧ IntegrableOn (fun p => bot p i) B volume ∧
        Integrable (fun pz => side pz i) (wallArea ν H) := by
    rw [hs]
    exact chimney_integrable_iff hH i
  have split {W : Set Vec3} (hW : closure (siloDomain B H) ⊆ W)
      {u : Vec3 → ℝ} (hu : ContDiffOn ℝ 1 u W) (i : Fin 3)
      (ht : Integrable (fun x => chimneyTraction H top bot side x i)
        (boundaryArea (siloDomain B H))) :
      ∫ x, u x * chimneyTraction H top bot side x i ∂boundaryArea (siloDomain B H) =
        (∫ p in B, u (mkVec3 p 0) * top p i) + (∫ p in B, u (mkVec3 p H) * bot p i) +
          ∫ pz, u (mkVec3 pz.1 pz.2) * side pz i ∂wallArea ν H := by
    have hint := IntegrableOn.continuousOn_mul_of_subset (hu.continuousOn.mono hW)
      (show IntegrableOn _ (frontier (siloDomain B H)) euclideanArea from ht)
      hbound.isCompact_closure isClosed_frontier.measurableSet frontier_subset_closure
    change Integrable _ (boundaryArea (siloDomain B H)) at hint
    rw [hs] at hint ⊢
    rw [integral_siloBoundaryMeasure hint.aestronglyMeasurable hint]
    simp only [chimneyTraction_top, chimneyTraction_bottom hH]
    congr 1
    apply integral_congr_ae
    filter_upwards [chimneyTraction_side (ν := ν) (H := H) (top := top) (bot := bot)
      (side := side)] with pz hp
    rw [hp]
  constructor
  · intro h
    exact ⟨fun i => (hi i).mp (h.trace i), fun W hW hs' u hu i =>
      (h.pairing W hW hs' u hu i).trans (split hs' hu i (h.trace i))⟩
  · rintro ⟨ht, hp⟩
    have ht' := fun i => (hi i).mpr (ht i)
    exact ⟨ho, hbound, harea, hσ, hb, ht', fun W hW hs' u hu i =>
      (hp W hW hs' u hu i).trans (split hs' hu i (ht' i)).symm⟩

/-! ## Shared horizontal faces -/

/-- Equality here is with respect to planar area on B, including the two
horizontal components that enter the shear moments. -/
structure ChimneyFaceAgreement (B : Set Vec2) (H : ℝ) (t t' : Vec3 → Vec3) : Prop where
  top : ∀ᵐ p ∂volume.restrict B, t (mkVec3 p 0) = t' (mkVec3 p 0)
  bottom : ∀ᵐ p ∂volume.restrict B, t (mkVec3 p H) = t' (mkVec3 p H)

/-- Restrict comparison to the open strip over B inside V. No other layer
over B outside V, or part of the boundary away from V, enters this proof.
For global ambient data one can supply `hA.patch V`. -/
theorem chimney_faces_agree (hB : IsOpen B) (hH : 0 < H)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : SharedPrismFaces A V B H) (hA : PatchNormal A V σ b t')
    (h : HDivTraction (siloDomain B H) σ b t) : ChimneyFaceAgreement B H t t' := by
  let W := V ∩ {x : Vec3 | horiz x ∈ B}
  have hs := SharedPrismFaces.local_prism hB H
  have ho : IsOpen W := hpr.1.inter hs.1
  have he : W ∩ siloDomain B H = W ∩ A := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hx, (hpr.2.2 x hx.1 hx.2).mpr hy.2⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx, hx.2, (hpr.2.2 x hx.1 hx.2).mp hy⟩
  have hl := (h.patch W).locality (hA.restrict inter_subset_left) ho he
  have face (z : ℝ) (hz : z = 0 ∨ z = H) (hw : ∀ p ∈ B, mkVec3 p z ∈ W) :
      ∀ᵐ p ∂volume.restrict B, t (mkVec3 p z) = t' (mkVec3 p z) := by
    have hle : siloBotMeasure B z ≤ boundaryArea (siloDomain B H) := by
      rw [← ha.horizontal hB.measurableSet, boundaryArea, frontier_siloDomain hB hH]
      apply Measure.restrict_mono _ le_rfl
      rintro _ ⟨p, hp, rfl⟩
      left
      rcases hz with rfl | rfl
      · exact Or.inl ⟨p, subset_closure hp, rfl⟩
      · exact Or.inr ⟨p, subset_closure hp, rfl⟩
    have hm := ae_of_ae_map (μ := volume.restrict B) (measurable_mkVec3_const z).aemeasurable
      (hl.filter_mono (ae_mono hle))
    filter_upwards [hm, ae_restrict_mem hB.measurableSet] with p hp hp' using hp (hw p hp')
  exact ⟨face 0 (Or.inl rfl) (fun p hp => ⟨(hpr.2.1 p hp).1, (hs.2.1 p hp).1⟩),
    face H (Or.inr rfl) (fun p hp => ⟨(hpr.2.1 p hp).2, (hs.2.1 p hp).2⟩)⟩

/-- Both resultants and both signed moments are the ambient ones. -/
theorem ChimneyFaceAgreement.loads (he : ChimneyFaceAgreement B H t t') :
    bottomForce B H t = bottomForce B H t' ∧ topSurcharge B t = topSurcharge B t' ∧
    bottomMoment B H t = bottomMoment B H t' ∧ topMoment B t = topMoment B t' := by
  refine ⟨integral_congr_ae ?_, integral_congr_ae ?_, integral_congr_ae ?_, integral_congr_ae ?_⟩
  · filter_upwards [he.bottom] with p hp using congrFun hp 2
  · filter_upwards [he.top] with p hp
    rw [hp]
  · filter_upwards [he.bottom] with p hp
    rw [hp]
  · filter_upwards [he.top] with p hp
    rw [hp]

/-! ## The moment bound and its load consequences -/

/-- The chimney law is imposed on the prism normal alone. For a general
wall the normal is unit and compression is prescribed. On smooth pieces
the defining functions allow both facts to be recovered from the bulk law. -/
structure MobilizedChimney (B : Set Vec2) (ν : Measure Vec2) (n : Vec2 → Vec2)
    (H μ : ℝ) (t : Vec3 → Vec3) : Prop where
  compression : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
    0 ≤ wallPressure n t pz) ∨ PlanarDefiningFunctions B ν n
  mobilized : ∀ᵐ pz ∂wallArea ν H, t (mkVec3 pz.1 pz.2) 2 = μ * wallPressure n t pz
  lateral : ∀ᵐ pz ∂wallArea ν H, wallLateral n t pz = 0

/-- The ceiling with the signed floor moment, the zero-shear specialization
and the rough-floor bound with the effective coefficient. -/
def ChimneyCeiling (B : Set Vec2) (H ρ g φ μ R U : ℝ) (t : Vec3 → Vec3) : Prop :=
  let L := μ / U
  let β := 2 * L * K_minus φ (L * R)
  let Q := topSurcharge B t * Real.exp (-β * H) +
    ρ * g * volume.real B * ((1 - Real.exp (-β * H)) / β)
  0 < U ∧ 0 < L ∧ 0 < β ∧ bottomForce B H t - L * bottomMoment B H t ≤ Q ∧
  ((∀ᵐ p ∂volume.restrict B, horiz (t (mkVec3 p H)) = 0) →
    bottomMoment B H t = 0 ∧ bottomForce B H t ≤ Q) ∧
  ∀ μb : ℝ, 0 ≤ μb →
    (∀ᵐ p ∂volume.restrict B, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
    L * R * min μb (Real.tan φ) < 1 →
    bottomForce B H t ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q

/-- The prism version of Theorem 5A. U is any a.e. upper bound on the
support function, in particular its essential supremum. The calculation
holds for every positive μ, including the stated range μ ≤ tan φ. -/
theorem chimney_mobilized
    (hB : IsOpen B) (hne : B.Nonempty) (hfr : volume (frontier B) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 < μ)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hdom : ∀ p ∈ B, vec2Norm p ≤ R) (hflux : PlanarFlux B ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (h : HDivTraction (siloDomain B H) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (siloDomain B H) σ φ 0)
    (hc : MobilizedChimney B ν n H μ t) (hM : topMoment B t = 0) :
    ChimneyCeiling B H ρ g φ μ R U t := by
  have hs := boundaryArea_siloDomain ha hB hfr hH hw
  have hfin : volume B ≠ ⊤ := by
    have hproj : B ⊆ horiz '' closure (siloDomain B H) := by
      intro p hp
      refine ⟨mkVec3 p (H / 2), subset_closure ?_, chimney_proj _ _⟩
      exact ⟨by simpa only [chimney_proj] using hp, half_pos hH, half_lt_self hH⟩
    have hh : Continuous horiz := by unfold horiz; fun_prop
    exact (measure_lt_top_mono hproj (h.bounded.isCompact_closure.image hh).measure_lt_top).ne
  have hpos : 0 < volume.real B := ENNReal.toReal_pos (hB.measure_ne_zero volume hne) hfin
  have hR : 0 ≤ R := by
    obtain ⟨p, hp⟩ := hne
    exact (Real.sqrt_nonneg _).trans (hdom p hp)
  have hwall : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
      0 ≤ wallPressure n t pz ∧ wallShear n t pz ≤ μ * wallPressure n t pz) ∨
      (PlanarDefiningFunctions B ν n ∧ ∀ᵐ pz ∂wallArea ν H, wallLateral n t pz = 0) := by
    rcases hc.compression with hp | hd
    · left
      filter_upwards [hp, hc.mobilized, hc.lateral] with pz ⟨hn, hnn⟩ hm hl
      refine ⟨hn, hnn, le_of_eq ?_⟩
      rw [wallShear, hm, hl, zero_pow (by decide : 2 ≠ 0), add_zero,
        Real.sqrt_sq (mul_nonneg hμ.le hnn)]
    · exact Or.inr ⟨hd, hc.lateral⟩
  obtain ⟨hU, hmoment, hrough⟩ := continuum_mobilized h hs hφ hH hμ hy hB.measurableSet
    hpos hfin hR hdom hflux hu hwall hc.mobilized hM
  have hL := div_pos hμ hU
  have hβ : 0 < 2 * (μ / U) * K_minus φ (μ / U * R) :=
    mul_pos (mul_pos two_pos hL) (K_minus_pos hφ)
  rw [expQuot, ite_eq_right hβ.ne'] at hmoment hrough
  refine ⟨hU, hL, hβ, hmoment, ?_, hrough⟩
  intro hf
  have hz : bottomMoment B H t = 0 := by
    unfold bottomMoment
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with p hp
    simp [hp]
  rw [hz, mul_zero, sub_zero] at hmoment
  exact ⟨hz, hmoment⟩

/-- The wall hypotheses can be verified on the prescribed side data
independently of either horizontal traction. -/
theorem MobilizedChimney.of_side
    (hp : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
      0 ≤ dotProduct (n pz.1) (horiz (side pz))) ∨ PlanarDefiningFunctions B ν n)
    (hm : ∀ᵐ pz ∂wallArea ν H, side pz 2 = μ * dotProduct (n pz.1) (horiz (side pz)))
    (hl : ∀ᵐ pz ∂wallArea ν H, dotProduct (horizTangent (n pz.1)) (horiz (side pz)) = 0) :
    MobilizedChimney B ν n H μ (chimneyTraction H top bot side) := by
  have he := chimneyTraction_side (ν := ν) (H := H) (top := top) (bot := bot) (side := side)
  constructor
  · refine hp.imp_left fun hn => ?_
    filter_upwards [he, hn] with pz ht h
    rw [wallPressure, ht]
    exact h
  · filter_upwards [he, hm] with pz ht h
    rw [wallPressure, ht]
    exact h
  · filter_upwards [he, hl] with pz ht h
    rw [wallLateral, ht]
    exact h

/-- Transfer the zero top moment inwards and all three conclusions outwards.
Floor friction, when used, is tested on the ambient traction. -/
theorem ChimneyFaceAgreement.transfer (he : ChimneyFaceAgreement B H t t')
    (hc : topMoment B t = 0 → ChimneyCeiling B H ρ g φ μ R U t)
    (hM : topMoment B t' = 0) : ChimneyCeiling B H ρ g φ μ R U t' := by
  obtain ⟨hf, hq, hm, hm₀⟩ := he.loads
  have h := hc (hm₀.trans hM)
  unfold ChimneyCeiling at h ⊢
  rw [hf, hq, hm] at h
  obtain ⟨hu, hL, hβ, hmoment, hsmooth, hrough⟩ := h
  refine ⟨hu, hL, hβ, hmoment, ?_, ?_⟩
  · intro hs
    apply hsmooth
    filter_upwards [he.bottom, hs] with p hp hs'
    rw [hp]
    exact hs'
  · intro μb hb hs hsmall
    refine hrough μb hb ?_ hsmall
    filter_upwards [he.bottom, hs] with p hp hs'
    rw [hp]
    exact hs'

/-- Theorem 5A for a prism inside an ambient body. Only local coincidence
at the two faces is used for identifying the four integrals. Containment
restricts the bulk yield law to the prism. No ambient wall law is needed. -/
theorem physical_chimney
    (hB : IsOpen B) (hne : B.Nonempty) (hfr : volume (frontier B) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 < μ)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hdom : ∀ p ∈ B, vec2Norm p ≤ R) (hflux : PlanarFlux B ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hsub : siloDomain B H ⊆ A) (hpr : SharedPrismFaces A V B H)
    (hA : PatchNormal A V σ (fun _ => (ρ * g) • eZ) t')
    (h : HDivTraction (siloDomain B H) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField A σ φ 0)
    (hc : MobilizedChimney B ν n H μ t) (hM : topMoment B t' = 0) :
    bottomForce B H t = bottomForce B H t' ∧ topSurcharge B t = topSurcharge B t' ∧
    bottomMoment B H t = bottomMoment B H t' ∧ topMoment B t = topMoment B t' ∧
    ChimneyCeiling B H ρ g φ μ R U t' := by
  have he := chimney_faces_agree hB hH ha hpr hA h
  obtain ⟨hf, hq, hm, hm₀⟩ := he.loads
  have hyB : YieldField (siloDomain B H) σ φ 0 :=
    Or.inl (ae_restrict_of_ae_restrict_of_subset hsub hy.mc)
  exact ⟨hf, hq, hm, hm₀, he.transfer
    (chimney_mobilized hB hne hfr hH hφ hμ ha hw hdom hflux hu h hyB hc) hM⟩

/-- With separate prescribed tractions the four signed face integrals
can be read directly from the data. Only the prism needs a yield law.
The ambient region may contain additional layers away from V. -/
theorem local_chimney
    (hB : IsOpen B) (hne : B.Nonempty) (hfr : volume (frontier B) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 < μ)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hdom : ∀ p ∈ B, vec2Norm p ≤ R) (hflux : PlanarFlux B ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hpr : SharedPrismFaces A V B H)
    (hA : PatchNormal A V σ (fun _ => (ρ * g) • eZ) t')
    (h : HDivTraction (siloDomain B H) σ (fun _ => (ρ * g) • eZ) (chimneyTraction H top bot side))
    (hy : YieldField (siloDomain B H) σ φ 0)
    (hp : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
      0 ≤ dotProduct (n pz.1) (horiz (side pz))) ∨ PlanarDefiningFunctions B ν n)
    (hm : ∀ᵐ pz ∂wallArea ν H, side pz 2 = μ * dotProduct (n pz.1) (horiz (side pz)))
    (hl : ∀ᵐ pz ∂wallArea ν H, dotProduct (horizTangent (n pz.1)) (horiz (side pz)) = 0)
    (hM : topMoment B t' = 0) :
    (∫ p in B, bot p 2) = bottomForce B H t' ∧ (∫ p in B, -(top p 2)) = topSurcharge B t' ∧
    (∫ p in B, dotProduct p (horiz (bot p))) = bottomMoment B H t' ∧
    (∫ p in B, -(dotProduct p (horiz (top p)))) = topMoment B t' ∧
    ChimneyCeiling B H ρ g φ μ R U t' := by
  have he := chimney_faces_agree hB hH ha hpr hA h
  have hc := chimney_mobilized hB hne hfr hH hφ hμ ha hw hdom hflux hu h hy
    (MobilizedChimney.of_side hp hm hl)
  have loads := he.loads
  simp only [bottomForce, topSurcharge, bottomMoment, topMoment,
    chimneyTraction_top, chimneyTraction_bottom hH] at loads
  obtain ⟨hf, hq, hb, ht⟩ := loads
  exact ⟨hf, hq, hb, ht, he.transfer hc hM⟩

end GranularArching
