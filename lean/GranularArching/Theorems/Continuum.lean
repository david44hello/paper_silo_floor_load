-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.RoofTrace
public import GranularArching.Theorems.Outlet
public import GranularArching.Theorems.Cohesive
public import GranularArching.Theorems.LocalCharts

/-!
# Continuum bounds with surface area and a weak normal functional

The divergence is specified by rowwise integration against scalar lifts.
The area identities below are geometric inputs. Each displayed law accepts
either of the two yield criteria with the parameters of Theorem 5B.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- A material at the displayed Mohr–Coulomb parameters, either directly or
through the Drucker–Prager parameter map. -/
def YieldField (Ω : Set Vec3) (σ : Vec3 → Mat3) (φ c : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x)) ∨
  ∃ a k : ℝ, 0 < a ∧ a < 1 / (2 * Real.sqrt 3) ∧ 0 ≤ k ∧
    φ = phiDP a ∧ c = cDP a k ∧ ∀ᵐ x ∂volume.restrict Ω, InDruckerPrager a k (σ x)

variable {Ω : Set Vec3} {σ : Vec3 → Mat3} {φ c : ℝ} {t b : Vec3 → Vec3}

theorem YieldField.mc (h : YieldField Ω σ φ c) :
    ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x) := by
  rcases h with h | ⟨a,k,ha,ha',hk,rfl,rfl,hd⟩
  · exact h
  · exact (dp_field ha ha' hk hd).mono fun _ hx => hx.1

theorem YieldField.zero (h : YieldField Ω σ φ 0) :
    ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x) := by
  simpa [InMohrCoulomb] using h.mc

/-- A variable cohesionless material may be compared at a uniform upper angle. -/
theorem YieldField.of_variable {θ : Vec3 → ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (h : ∀ᵐ x ∂volume.restrict Ω,
      0 < θ x ∧ θ x ≤ φ ∧ InMohrCoulombZero (θ x) (σ x)) :
    YieldField Ω σ φ 0 := by
  left
  filter_upwards [h] with x ⟨hp,hle,hm⟩
  have hx : InMohrCoulomb (θ x) 0 (σ x) := by simpa [InMohrCoulomb] using hm
  simpa using theorem_5C_heterogeneous_cone_inclusion
    ⟨hp,hle.trans_lt hφ.2⟩ hφ hle (pc := 0) (by simp) hx

/-- Theorem 2B, zero body force and zero traction on a free boundary patch. -/
theorem continuum_unloaded {Γ : Set Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (h : HDivTraction Ω σ b t) (hd : YieldField Ω σ φ 0)
    (hreg : interior (closure Ω) = Ω) (hconn : IsPreconnected Ω)
    (hΓ : ∃ W : Set Vec3, IsOpen W ∧ Γ = W ∩ frontier Ω) (hne : Γ.Nonempty)
    (hfree : ∀ᵐ x ∂(boundaryArea Ω).restrict Γ, t x = 0)
    (hdiv : ∀ᵐ x ∂volume.restrict Ω, b x = 0) :
    ∀ᵐ x ∂volume.restrict Ω, σ x = 0 :=
  theorem_2B_no_self_locking_of_free_patch hφ hreg hconn hΓ hne
    (boundaryArea_supported Ω) hfree (h.body rfl).stress hdiv h.gaussGreen hd.zero

variable {D : Set Vec2} {ν : Measure Vec2} {n : Vec2 → Vec2}
    {H R ρ g μw U L μe : ℝ}

/-- Theorems 1B and 5A. The roof carries either the explicit shear law
or one-sided flux limits of an admissible interior stress. -/
theorem continuum_eikonal
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    bottomForce D H t ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      topSurcharge (eikonalCapProj D H φ) t -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) := by
  have har : HasEikonalGraphArea D H φ (boundaryArea (eikonalSolid D H φ)) :=
    ha.eikonal hD hp hfr hH hφ
  have ht := ((h.body (har.eq_eikonalBoundaryMeasure hD hp hφ)).tests (fun _ => eZ) contDiff_const)
  refine theorem_1B_eikonal_floor (σ := σ) hH.le hφ hD.measurableSet hfin ?_ ht.1 ht.2.2
  rcases hl with hl | hl
  · exact hasEikonalRoofRepresentation_of_graph hD hp hφ har h.gaussGreen hl
  · exact roof_representation_of_limits hD hp hfr hH hφ ha h hy.mc hl

/-- Theorems 2A and 5A with the smooth chimney alternative and rough floor. -/
theorem continuum_mobilized
    (h : HDivTraction (siloDomain D H) σ (fun _ => (ρ*g) • eZ) t)
    (hs : boundaryArea (siloDomain D H) = siloBoundaryMeasure D ν H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hH : 0 < H) (hw : 0 < μw)
    (hy : YieldField (siloDomain D H) σ φ 0)
    (hD : MeasurableSet D) (hpos : 0 < volume.real D) (hfin : volume D ≠ ⊤)
    (hR : 0 ≤ R) (hdom : ∀ p ∈ D, vec2Norm p ≤ R)
    (hflux : PlanarFlux D ν n) (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hwall : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
        0 ≤ wallPressure n t pz ∧ wallShear n t pz ≤ μw * wallPressure n t pz) ∨
      (PlanarDefiningFunctions D ν n ∧ ∀ᵐ pz ∂wallArea ν H, wallLateral n t pz = 0))
    (hmob : ∀ᵐ pz ∂wallArea ν H, t (mkVec3 pz.1 pz.2) 2 = μw * wallPressure n t pz)
    (hM : topMoment D t = 0) :
    let L := μw / U
    let β := 2 * L * K_minus φ (L * R)
    let Q := topSurcharge D t * Real.exp (-β * H) + ρ * g * volume.real D * expQuot β H
    0 < U ∧ bottomForce D H t - L * bottomMoment D H t ≤ Q ∧
    ∀ μb : ℝ, 0 ≤ μb →
      (∀ᵐ p ∂volume.restrict D, vec2Norm (horiz (t (mkVec3 p H))) ≤ μb * t (mkVec3 p H) 2) →
      L * R * min μb (Real.tan φ) < 1 →
      bottomForce D H t ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q :=
  mobilized_column (h.body hs) hφ hH hw hy.zero hD hpos hfin hR hdom hflux hu
    (hwall.imp_right fun hh => ⟨WallCharts.of_planar hh.1 H,hh.2⟩) hmob hM

/-- Theorems 1A and 2B with raw or effective wall coefficient and both rough floor laws. -/
theorem continuum_silo
    (h : HDivTraction (siloDomain D H) σ (fun _ => (ρ*g) • eZ) t)
    (hs : boundaryArea (siloDomain D H) = siloBoundaryMeasure D ν H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hH : 0 < H) (hρg : 0 ≤ ρ * g) (hw : 0 ≤ μw)
    (hy : YieldField (siloDomain D H) σ φ 0)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hR : 0 ≤ R) (hdom : ∀ p ∈ D, vec2Norm p ≤ R)
    (he : (μe = μw ∧ (∀ᵐ pz ∂wallArea ν H,
        vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n t pz)) ∨
        (μe = min μw (Real.tan φ) ∧ PlanarDefiningFunctions D ν n))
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
      bottomForce D H t ≤ (1 / (1 - L * R * eff)) * upper :=
  silo_two_sided (h.body hs) hφ hH hρg hw hy.zero hD hfin hR hdom
    (he.imp_right fun hh => ⟨hh.1,WallCharts.of_planar hh.2 H⟩) hfr hcorner hL het hM

end GranularArching
