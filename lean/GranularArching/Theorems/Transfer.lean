-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloBounds
public import GranularArching.Theorems.PhysicalTrace
public import GranularArching.Theorems.VariableRoof
public import GranularArching.Theorems.DruckerPrager
public import GranularArching.Theorems.Mound
public import GranularArching.Theorems.Unlock

/-! # Yield-law substitutions on a whole body -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {Ω : Set Vec3} {σ : Vec3 → Mat3} {b t : Vec3 → Vec3}
    {a k H φ ρ g : ℝ} {D : Set Vec2}

/-- Field version of 5B. Besides the volume law, the pressure and shear
transfer simultaneously for every unit direction at almost every point. -/
theorem dp_field (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3)) (hk : 0 ≤ k)
    (hd : ∀ᵐ x ∂volume.restrict Ω, InDruckerPrager a k (σ x)) :
    ∀ᵐ x ∂volume.restrict Ω,
      InMohrCoulomb (phiDP a) (cDP a k) (σ x) ∧
      ∀ n : Vec3, vec3NormSq n = 1 →
        -cDP a k / Real.tan (phiDP a) ≤ normalStress (σ x) n ∧
        vec3Norm (shearTraction (σ x) n) ≤ normalStress (σ x) n * Real.tan (phiDP a) + cDP a k := by
  filter_upwards [hd] with x hx
  have h := theorem_5B_cone_inclusion ha ha' hk hx
  exact ⟨h,(lemma_1_mc_equiv (phiDP_mem_Ioo ha ha') hx.1).mp h⟩

/-- Transfer any cohesionless load theorem on a fixed body. The same field,
divergence and boundary traction are retained. In particular this applies to
the wall and floor inequalities, the two hopper laws and the mound. -/
theorem dp_transfer {μ : Measure Vec3} {P : Prop}
    (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3))
    (h : HDivTraction Ω σ b t) (hs : boundaryArea Ω = μ)
    (hd : ∀ᵐ x ∂volume.restrict Ω, InDruckerPrager a 0 (σ x))
    (law : Body Ω μ σ b t → (0 < phiDP a ∧ phiDP a < Real.pi / 2) →
      (∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero (phiDP a) (σ x)) → P) : P := by
  apply law (h.body hs) (phiDP_mem_Ioo ha ha')
  filter_upwards [dp_field ha ha' le_rfl hd] with x hx
  simpa [InMohrCoulomb, cDP] using hx.1

/-- Theorem 2B in the cohesionless Drucker–Prager model. -/
theorem dp_no_self_locking {Γ : Set Vec3}
    (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3))
    (h : HDivTraction Ω σ b t) (hd : ∀ᵐ x ∂volume.restrict Ω, InDruckerPrager a 0 (σ x))
    (hreg : interior (closure Ω) = Ω) (hconn : IsPreconnected Ω)
    (hΓ : ∃ W : Set Vec3, IsOpen W ∧ Γ = W ∩ frontier Ω) (hne : Γ.Nonempty)
    (hfree : ∀ᵐ x ∂(boundaryArea Ω).restrict Γ, t x = 0)
    (hdiv : ∀ᵐ x ∂volume.restrict Ω, b x = 0) :
    ∀ᵐ x ∂volume.restrict Ω, σ x = 0 := by
  apply dp_transfer ha ha' h rfl hd
  intro body hφ hMC
  exact theorem_2B_no_self_locking_of_free_patch hφ hreg hconn hΓ hne
    (boundaryArea_supported Ω) hfree body.stress hdiv body.gg hMC

/-- A matrix trace on the roof, distinct from any choice of representative
of the bulk field on a volume-null set. -/
def DPRoofTrace (D : Set Vec2) (H a k : ℝ) (t : Vec3 → Vec3) : Prop :=
  ∀ᵐ x ∂boundaryArea (eikonalSolid D H (phiDP a)), x 2 ∈ Ioo 0 H →
    ∃ A : Mat3, InDruckerPrager a k A ∧
      A.mulVec (graphNormal (eikonalElevation D H (phiDP a)) (horiz x)) = t x

/-- The 5B substitution on a physical eikonal graph for silos and trapdoors.
The input on the interior roof is the original DP trace, not a volume-a.e. claim. -/
theorem dp_eikonal_floor
    (ha : 0 < a) (ha' : a < 1 / (2 * Real.sqrt 3)) (hk : 0 ≤ k)
    (hD : IsOpen D) (hp : D ≠ univ) (hfin : volume D ≠ ⊤) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (harea : SatisfiesGraphAreaFormula euclideanArea)
    (h : HDivTraction (eikonalSolid D H (phiDP a)) σ (fun _ => (ρ*g) • eZ) t)
    (ht : DPRoofTrace D H a k t) :
    bottomForce D H t ≥
      ρ * g * (∫ p in D, eikonalHeight D H (phiDP a) p) +
      (∫ p in eikonalCapProj D H (phiDP a), -(t (mkVec3 p 0) 2)) -
      (cDP a k / Real.tan (phiDP a)) * volume.real (eikonalRoofProj D H (phiDP a)) := by
  have hφ := phiDP_mem_Ioo ha ha'
  have hg : HasEikonalGraphArea D H (phiDP a) (boundaryArea (eikonalSolid D H (phiDP a))) :=
    harea.eikonal hD hp hfr hH hφ
  refine theorem_1B_eikonal_floor_of_graph hH.le hφ hD hfin hg h.gaussGreen ?_
    (((h.body rfl).tests (fun _ => eZ) contDiff_const).2.2)
  filter_upwards [hg.ae_normal_iff hD hp hφ,ht] with x hn hx
  intro hz
  obtain ⟨A,hA,he⟩ := hx hz
  let n := graphNormal (eikonalElevation D H (phiDP a)) (horiz x)
  have hu := ((hn hz n).mp rfl).1
  have hmc := theorem_5B_cone_inclusion ha ha' hk hA
  rw [← he]
  exact ((lemma_1_mc_equiv hφ hA.1).mp hmc n hu).2

/-- Theorem 5C(iv), with a variable cohesion field and unilateral contact.
The first moment in the correction is geometric, and W uses the actual weight. -/
theorem variable_mound_contact {ν : Measure Vec3} {R φmin cmax : ℝ}
    {ρg θ c : Vec3 → ℝ}
    (h : Body Ω (moundBaseMeasure D + ν) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hmin : 0 < φmin)
    (hW : 0 < ∫ x in Ω, ρg x) (hD : MeasurableSet D)
    (hR : ∀ p ∈ D, vec2NormSq p ≤ R ^ 2)
    (hz : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ x 2)
    (hb : ∀ᵐ x ∂volume.restrict Ω, φmin ≤ θ x ∧ θ x ≤ φ ∧ 0 ≤ c x ∧ c x ≤ cmax)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb (θ x) (c x) (σ x))
    (hfree : ∀ᵐ x ∂ν, t x = 0)
    (hn : ∀ᵐ p ∂volume.restrict D, 0 ≤ -(t (mkVec3 p 0) 2)) :
    let W := ∫ x in Ω, ρg x
    let I := (∫ x in Ω, vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in Ω, x 2 ^ 2 * ρg x) / W
    let P := (∫ p in D, vec2NormSq p * (-(t (mkVec3 p 0) 2))) / W
    let Z := (∫ x in Ω, x 2) / W
    let ce := eikonalEffectiveCohesion Ω θ c φ
    max 0 (I + 2 * K_a φ * J - 8 * ce * Real.sqrt (K_a φ) * Z) ≤ P ∧
    P ≤ min (R ^ 2) (I + 2 * K_p φ * J + 8 * ce * Real.sqrt (K_p φ) * Z) := by
  have hupper := eikonal_shift_bounded_of_bounds hmin hφ.2 hb
  have hm := theorem_5C_heterogeneous_cone_inclusion_ae (σ := σ) hφ hupper (by
    filter_upwards [hb,hMC] with x hx he using ⟨hmin.trans_le hx.1,hx.2.1,he⟩)
  have hc := mound_bracket_contact h hφ hW hD hR hz hm hfree hn
  exact ⟨hc.1,hc.2.1⟩

end GranularArching
