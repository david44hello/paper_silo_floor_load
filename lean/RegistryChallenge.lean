-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import RegistryChallenge.Core
public import RegistryChallenge.Free
public import RegistryChallenge.Test
public import RegistryChallenge.Physical
public import RegistryChallenge.Graph
public import RegistryChallenge.Limits
public import RegistryChallenge.Wall
public import RegistryChallenge.Normals
public import RegistryChallenge.Cylinder
public import RegistryChallenge.Hopper
public import RegistryChallenge.Outlet
public import RegistryChallenge.Law
public import RegistryChallenge.Prism

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

section

variable {Ω : Set Vec3} {σ : Vec3 → Mat3} {φ c : ℝ} {t b : Vec3 → Vec3}

theorem theorem_2B_no_self_locking_of_weak_free_patch
    {Ω Γ : Set Vec3} {σ : Vec3 → Mat3} {φ : ℝ}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hΓ : ∃ W : Set Vec3, IsOpen W ∧ Γ = W ∩ frontier Ω)
    (hext : ∃ p ∈ Γ, p ∈ closure (closure Ω)ᶜ)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulombZero φ (σ x))
    (heq : SatisfiesFreePatchEquilibrium Ω Γ σ) :
    ∀ᵐ x ∂volume.restrict Ω, σ x = 0 := by
  sorry

variable {D : Set Vec2} {ν : Measure Vec2} {n : Vec2 → Vec2}
    {H R ρ g μw U L μe : ℝ}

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
      bottomForce D H t ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q := by
  sorry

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
      bottomForce D H t ≤ (1 / (1 - L * R * eff)) * upper := by
  sorry

end

section

variable {A B V : Set Vec3} {σ : Vec3 → Mat3} {b t t' : Vec3 → Vec3}

variable {D : Set Vec2} {H φ : ℝ}

variable {U : Set Vec3}

theorem local_floor {ρ g c : ℝ}
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : SharedPrismFaces A U D H)
    (hA : PatchNormal A U σ (fun _ => (ρ * g) • eZ) t')
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    bottomForce D H t' ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      topSurcharge (eikonalCapProj D H φ) t' -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) ∧
    (D.Nonempty → 0 < ρ * g → c = 0 → 0 ≤ topSurcharge (eikonalCapProj D H φ) t' →
      0 < bottomForce D H t') := by
  sorry

end

section

variable {H φ R ρ g Z0 α δw : ℝ} {σ : Vec3 → Mat3} {t : Vec3 → Vec3}
    {μWall : Measure Vec3}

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
  sorry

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
  sorry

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
  sorry

variable {B : Set Vec2} {height : Vec2 → ℝ} {ν : Measure Vec3} {ρg : Vec3 → ℝ}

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
  sorry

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
  sorry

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
  sorry

end

end GranularArching
