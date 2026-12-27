-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.DiskEikonal
public import GranularArching.Theorems.Roof
public import GranularArching.Theorems.Unification

/-!
# Theorem 5C(i). Eikonal floors with spatially varying density and yield parameters

The pressure shift is an essential supremum for volume on the ambient body.
The trace on the sloping roof needs a separate bound for the graph measure.
The Gauss--Green identity and the unit horizontal direction are supplied as
in `HasEikonalRoofRepresentation`. The body force varies throughout the solid.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open MeasureTheory Set

namespace GranularArching

variable {Ω : Set Vec3} {D : Set Vec2} {H φmax ρmin g : ℝ}
  {ρ φ c : Vec3 → ℝ} {σ : Vec3 → Mat3} {t_n divσ : Vec3 → Vec3}

/-- The volume essential supremum of the local pressure shift on the whole body. -/
def eikonalCohesionShift (Ω : Set Vec3) (φ c : Vec3 → ℝ) : ℝ :=
  essSup (fun x => c x / Real.tan (φ x)) (volume.restrict Ω)

/-- Effective cohesion at the largest friction angle. -/
def eikonalEffectiveCohesion (Ω : Set Vec3) (φ c : Vec3 → ℝ) (φmax : ℝ) : ℝ :=
  eikonalCohesionShift Ω φ c * Real.tan φmax

/-- Bounded cohesion and a positive lower angle give the finite upper bound
needed for the real-valued essential supremum. -/
lemma eikonal_shift_bounded_of_bounds {φmin cmax : ℝ}
    (hmin : 0 < φmin) (hmax : φmax < Real.pi / 2)
    (hb : ∀ᵐ x ∂volume.restrict Ω,
      φmin ≤ φ x ∧ φ x ≤ φmax ∧ 0 ≤ c x ∧ c x ≤ cmax) :
    ∃ b : ℝ, ∀ᵐ x ∂volume.restrict Ω, c x / Real.tan (φ x) ≤ b := by
  refine ⟨cmax / Real.tan φmin, ?_⟩
  filter_upwards [hb] with x ⟨hl, hu, hc, hc'⟩
  have hlt := hu.trans_lt hmax
  have ht := tan_pos_of_mem_Ioo ⟨hmin, hl.trans_lt hlt⟩
  have hmono : Real.tan φmin ≤ Real.tan (φ x) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hl.trans_lt hlt⟩
      ⟨by linarith [Real.pi_pos], hlt⟩ hl
  exact div_le_div₀ (hc.trans hc') hc' ht hmono

/-- The interior inclusion holds up to a volume null set, with no implied
statement about values or normal traces on a roof. -/
theorem theorem_5C_heterogeneous_cone_inclusion_ae
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hb : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict Ω, c x / Real.tan (φ x) ≤ b)
    (hσ : ∀ᵐ x ∂volume.restrict Ω,
      0 < φ x ∧ φ x ≤ φmax ∧ InMohrCoulomb (φ x) (c x) (σ x)) :
    ∀ᵐ x ∂volume.restrict Ω,
      InMohrCoulomb φmax (eikonalEffectiveCohesion Ω φ c φmax) (σ x) := by
  have hpc : ∀ᵐ x ∂volume.restrict Ω,
      c x / Real.tan (φ x) ≤ eikonalCohesionShift Ω φ c :=
    ae_le_essSup (f := fun x => c x / Real.tan (φ x)) hb
  filter_upwards [hσ, hpc] with x ⟨hl, hu, h⟩ hx
  exact theorem_5C_heterogeneous_cone_inclusion ⟨hl, hu.trans_lt hmax.2⟩ hmax hu hx h

lemma eikonalEffectiveCohesion_eq_zero (hΩ : volume Ω ≠ 0)
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x = 0) :
    eikonalEffectiveCohesion Ω φ c φmax = 0 := by
  have hz : (fun x => c x / Real.tan (φ x)) =ᵐ[volume.restrict Ω] fun _ => 0 := by
    filter_upwards [hc] with x hx
    simp [hx]
  have hne : volume.restrict Ω ≠ 0 := mt Measure.restrict_eq_zero.mp hΩ
  unfold eikonalEffectiveCohesion eikonalCohesionShift
  rw [essSup_congr_ae hz, essSup_const 0 hne, zero_mul]

/-- Local plane law on a normal `n` implies both parts of the effective law.
The shifted normal stress, which is nonnegative even in tension, multiplies
the tangent of the friction angle. -/
lemma eikonal_effective_traction {n t : Vec3} {a k pc : ℝ}
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2) (ha : 0 < a) (hle : a ≤ φmax)
    (hp : k / Real.tan a ≤ pc)
    (hn : -k / Real.tan a ≤ dotProduct n t)
    (ht : vec3Norm (t - dotProduct n t • n) ≤ dotProduct n t * Real.tan a + k) :
    -(pc * Real.tan φmax) / Real.tan φmax ≤ dotProduct n t ∧
    vec3Norm (t - dotProduct n t • n) ≤
      dotProduct n t * Real.tan φmax + pc * Real.tan φmax := by
  have hta := tan_pos_of_mem_Ioo ⟨ha, hle.trans_lt hmax.2⟩
  have htm := tan_pos_of_mem_Ioo hmax
  have hmono : Real.tan a ≤ Real.tan φmax :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hle.trans_lt hmax.2⟩
      ⟨by linarith [Real.pi_pos], hmax.2⟩ hle
  rw [neg_div] at hn
  rw [neg_div, mul_div_cancel_right₀ _ htm.ne']
  refine ⟨(neg_le_neg hp).trans hn, ht.trans ?_⟩
  calc
    dotProduct n t * Real.tan a + k =
        (dotProduct n t + k / Real.tan a) * Real.tan a := by
          rw [add_mul, div_mul_cancel₀ _ hta.ne']
    _ ≤ (dotProduct n t + pc) * Real.tan φmax :=
      mul_le_mul (add_le_add_right hp _) hmono hta.le (by linarith)
    _ = _ := add_mul _ _ _

/-- Graph parametrization used in `eikonalRoofMeasure`. -/
def eikonalRoofPoint (D : Set Vec2) (H φmax : ℝ) (p : Vec2) : Vec3 :=
  mkVec3 p (H - distBoundary D p / Real.tan φmax)

lemma measurable_eikonalRoofPoint (D : Set Vec2) (H φmax : ℝ) :
    Measurable (eikonalRoofPoint D H φmax) := by
  have hd : Continuous (distBoundary D) :=
    (Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  exact measurable_mkVec3_prod.comp
    (measurable_id.prodMk (continuous_const.sub (hd.div_const (Real.tan φmax))).measurable)

/-- The unit direction and the local plane law on the sloping graph, given
almost everywhere on its projection. The graph angle is fixed at `φmax`,
while the law uses the material parameters at the point of the graph. -/
def HasLocalEikonalRoofTrace (D : Set Vec2) (H φmax : ℝ) (φ c : Vec3 → ℝ)
    (t_n : Vec3 → Vec3) : Prop :=
  ∃ u : Vec2 → Vec2, ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φmax),
    let x := eikonalRoofPoint D H φmax p
    let n := eikonalRoofNormal φmax (u p)
    vec2NormSq (u p) = 1 ∧ 0 < φ x ∧ φ x ≤ φmax ∧
    -c x / Real.tan (φ x) ≤ dotProduct n (t_n x) ∧
    vec3Norm (t_n x - dotProduct n (t_n x) • n) ≤
      dotProduct n (t_n x) * Real.tan (φ x) + c x

/-- The two bounds on the shift concern different measures. The volume bound
ensures the real essential supremum is well defined for a non-null body.
The surface bound is a separate compatibility condition on the representatives
of the material fields used for the trace. -/
structure HasVariableEikonalRoofRepresentation (Ω : Set Vec3) (D : Set Vec2)
    (H φmax : ℝ) (φ c : Vec3 → ℝ) (σ : Vec3 → Mat3) (divσ t_n : Vec3 → Vec3) : Prop where
  gaussGreen : SatisfiesGaussGreen (eikonalSolid D H φmax)
    (eikonalBoundaryMeasure D H φmax) σ divσ t_n
  localTrace : HasLocalEikonalRoofTrace D H φmax φ c t_n
  volumeNonzero : volume Ω ≠ 0
  volumeBound : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict Ω, c x / Real.tan (φ x) ≤ b
  roofBound : ∀ᵐ x ∂eikonalRoofMeasure D H φmax,
    c x / Real.tan (φ x) ≤ eikonalCohesionShift Ω φ c

/-- Pull a surface bound back to the projection, using the nonzero surface
factor. This step does not use a volume-a.e. restriction to the graph. -/
lemma ae_eikonalRoofPoint_of_ae_roof {P : Vec3 → Prop}
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (h : ∀ᵐ x ∂eikonalRoofMeasure D H φmax, P x) :
    ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φmax), P (eikonalRoofPoint D H φmax p) := by
  have hne : ENNReal.ofReal (1 / Real.sin φmax) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos one_pos (sin_pos_of_mem_Ioo hmax))).ne'
  apply (Measure.ae_ennreal_smul_measure_iff hne).mp
  exact ae_of_ae_map (measurable_eikonalRoofPoint D H φmax).aemeasurable h

/-- Any surface upper bound `pc` gives the effective roof law. -/
theorem HasLocalEikonalRoofTrace.effective {pc : ℝ}
    (h : HasLocalEikonalRoofTrace D H φmax φ c t_n)
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hGG : SatisfiesGaussGreen (eikonalSolid D H φmax)
      (eikonalBoundaryMeasure D H φmax) σ divσ t_n)
    (hpc : ∀ᵐ x ∂eikonalRoofMeasure D H φmax, c x / Real.tan (φ x) ≤ pc) :
    HasEikonalRoofRepresentation D H φmax (pc * Real.tan φmax) σ divσ t_n := by
  obtain ⟨u, hu⟩ := h
  refine ⟨hGG, u, ?_⟩
  filter_upwards [hu, ae_eikonalRoofPoint_of_ae_roof hmax hpc] with p hp hb
  obtain ⟨hnorm, ha, hle, hn, ht⟩ := hp
  exact ⟨hnorm, eikonal_effective_traction hmax ha hle hb hn ht⟩

theorem HasVariableEikonalRoofRepresentation.effective
    (h : HasVariableEikonalRoofRepresentation Ω D H φmax φ c σ divσ t_n)
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2) :
    HasEikonalRoofRepresentation D H φmax
      (eikonalEffectiveCohesion Ω φ c φmax) σ divσ t_n :=
  h.localTrace.effective hmax h.gaussGreen h.roofBound

/-! ## The weight of the eikonal solid -/

lemma eikonalSolid_subset_siloDomain (D : Set Vec2) (H φmax : ℝ) :
    eikonalSolid D H φmax ⊆ siloDomain D H := by
  rintro x ⟨hx, hz, hH⟩
  exact ⟨hx, lt_of_le_of_lt (sub_nonneg.mpr (min_le_left _ _)) hz, hH⟩

/-- Bounded measurable density on the ambient body gives an integrable
weight density on the solid and the lower estimate with `ρmin`. -/
theorem eikonal_weight_lower_bound {ρmax : ℝ}
    (hH : 0 ≤ H) (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hsub : eikonalSolid D H φmax ⊆ Ω)
    (hρm : AEStronglyMeasurable ρ (volume.restrict Ω))
    (hρ : ∀ᵐ x ∂volume.restrict Ω, ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hmin : 0 ≤ ρmin) (hg : 0 ≤ g) :
    IntegrableOn (fun x => ρ x * g) (eikonalSolid D H φmax) volume ∧
    ρmin * g * (∫ p in D, eikonalHeight D H φmax p) ≤
      ∫ x in eikonalSolid D H φmax, ρ x * g := by
  have hK : volume (eikonalSolid D H φmax) ≠ ⊤ := volume_eikonalSolid_ne_top hfin H φmax
  have hb := ae_restrict_of_ae_restrict_of_subset hsub hρ
  have hi : Integrable (fun _ => ρmax) (volume.restrict (eikonalSolid D H φmax)) :=
    integrableOn_const hK
  have hρi : Integrable ρ (volume.restrict (eikonalSolid D H φmax)) :=
    hi.mono_nonneg (hρm.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hb.mono fun _ hx => hmin.trans hx.1) (hb.mono fun _ hx => hx.2)
  have hw := hρi.mul_const g
  refine ⟨hw, ?_⟩
  calc
    _ = ∫ _ in eikonalSolid D H φmax, ρmin * g := by
      rw [setIntegral_const, smul_eq_mul, volume_real_eikonalSolid hH hmax hD hfin, mul_comm]
    _ ≤ _ := integral_mono_ae (integrableOn_const hK) hw
      (hb.mono fun _ hx => mul_le_mul_of_nonneg_right hx.1 hg)

/-- Mass before multiplication by gravity. -/
theorem eikonal_mass_lower_bound {ρmax : ℝ}
    (hH : 0 ≤ H) (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hsub : eikonalSolid D H φmax ⊆ Ω)
    (hρm : AEStronglyMeasurable ρ (volume.restrict Ω))
    (hρ : ∀ᵐ x ∂volume.restrict Ω, ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hmin : 0 ≤ ρmin) :
    IntegrableOn ρ (eikonalSolid D H φmax) volume ∧
    ρmin * (∫ p in D, eikonalHeight D H φmax p) ≤ ∫ x in eikonalSolid D H φmax, ρ x := by
  simpa only [mul_one] using eikonal_weight_lower_bound hH hmax hD hfin hsub hρm hρ hmin
    (show (0 : ℝ) ≤ 1 from zero_le_one)

/-! ## Vertical balance and the two roof estimates -/

/-- Vertical balance for an integrable, spatially varying body force. A bound
on the vertical roof traction by `sin φmax * P` costs exactly the integral of
`P` on the projection. The cap term retains the sign of the surcharge. -/
theorem eikonal_floor_of_projected_bound {P : Vec2 → ℝ}
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hGG : SatisfiesGaussGreen (eikonalSolid D H φmax) (eikonalBoundaryMeasure D H φmax)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (hw : IntegrableOn (fun x => ρ x * g) (eikonalSolid D H φmax) volume)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure D H φmax))
    (hP : IntegrableOn P (eikonalRoofProj D H φmax) volume)
    (hroof : ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φmax),
      t_n (eikonalRoofPoint D H φmax p) 2 ≤ Real.sin φmax * P p) :
    bottomForce D H t_n ≥ (∫ x in eikonalSolid D H φmax, ρ x * g) +
      topSurcharge (eikonalCapProj D H φmax) t_n - ∫ p in eikonalRoofProj D H φmax, P p := by
  have hez (v : Vec3) : dotProduct eZ v = v 2 := by
    simp [eZ, dotProduct, Fin.sum_univ_three]
  have hforce (x : Vec3) : dotProduct eZ ((ρ x * g) • eZ) = ρ x * g := by
    simp [eZ]
  have htest := hGG univ (fun _ => eZ) isOpen_univ (subset_univ _) contDiffOn_const
  simp only [hforce, hez, gradVec_const, frobInner_zero_left, integral_zero, add_zero] at htest
  have hbal := htest hw integrableOn_zero hb
  unfold eikonalBoundaryMeasure at hb hbal
  have hbase := hb.left_of_add_measure
  have hbottom := hbase.left_of_add_measure
  have hcap := hbase.right_of_add_measure
  have hr := hb.right_of_add_measure
  rw [integral_add_measure hbase hr, integral_add_measure hbottom hcap,
    siloBotMeasure, integral_map (measurable_mkVec3_const H).aemeasurable
      hbottom.aestronglyMeasurable,
    integral_map (measurable_mkVec3_const 0).aemeasurable hcap.aestronglyMeasurable] at hbal
  have hs := sin_pos_of_mem_Ioo hmax
  have hle : (∫ x, t_n x 2 ∂eikonalRoofMeasure D H φmax) ≤
      ∫ p in eikonalRoofProj D H φmax, P p := by
    have hm := measurable_eikonalRoofPoint D H φmax
    have hne : ENNReal.ofReal (1 / Real.sin φmax) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos one_pos hs)).ne'
    have hri : Integrable (fun p => t_n (eikonalRoofPoint D H φmax p) 2)
        (volume.restrict (eikonalRoofProj D H φmax)) :=
      (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp
        ((integrable_map_measure hr.aestronglyMeasurable hm.aemeasurable).mp hr)
    have hmono := integral_mono_ae hri (hP.integrable.const_mul (Real.sin φmax)) hroof
    rw [integral_const_mul] at hmono
    change (∫ x, t_n x 2 ∂((ENNReal.ofReal (1 / Real.sin φmax)) •
      volume.restrict (eikonalRoofProj D H φmax)).map (eikonalRoofPoint D H φmax)) ≤ _
    rw [integral_map hm.aemeasurable hr.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hs.le), smul_eq_mul, one_div,
      inv_mul_le_iff₀ hs]
    exact hmono
  unfold bottomForce topSurcharge
  rw [integral_neg]
  linarith only [hbal, hle]

/-- With an integrable local shift on the projection one can retain the
spatially varying roof cost itself, without any uniform shift hypothesis. -/
theorem theorem_5C_local_eikonal_floor
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hGG : SatisfiesGaussGreen (eikonalSolid D H φmax) (eikonalBoundaryMeasure D H φmax)
      σ (fun x => (ρ x * g) • eZ) t_n)
    (htrace : HasLocalEikonalRoofTrace D H φmax φ c t_n)
    (hw : IntegrableOn (fun x => ρ x * g) (eikonalSolid D H φmax) volume)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure D H φmax))
    (hi : IntegrableOn (fun p => c (eikonalRoofPoint D H φmax p) /
      Real.tan (φ (eikonalRoofPoint D H φmax p))) (eikonalRoofProj D H φmax) volume) :
    bottomForce D H t_n ≥ (∫ x in eikonalSolid D H φmax, ρ x * g) +
      topSurcharge (eikonalCapProj D H φmax) t_n -
      ∫ p in eikonalRoofProj D H φmax, c (eikonalRoofPoint D H φmax p) /
        Real.tan (φ (eikonalRoofPoint D H φmax p)) := by
  apply eikonal_floor_of_projected_bound hmax hGG hw hb hi
  obtain ⟨u, hu⟩ := htrace
  filter_upwards [hu] with p hp
  obtain ⟨hnorm, ha, hle, hn, ht⟩ := hp
  exact theorem_5C_heterogeneous_roof_bound ⟨ha, hle.trans_lt hmax.2⟩ hmax hle hnorm hn ht

/-- Theorem 1B with the actual weight integral, for an effective roof law
and any integrable density times gravity. -/
theorem eikonal_floor_of_variable_density {k : ℝ}
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2) (hfin : volume D ≠ ⊤)
    (hEik : HasEikonalRoofRepresentation D H φmax k σ (fun x => (ρ x * g) • eZ) t_n)
    (hw : IntegrableOn (fun x => ρ x * g) (eikonalSolid D H φmax) volume)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure D H φmax)) :
    bottomForce D H t_n ≥ (∫ x in eikonalSolid D H φmax, ρ x * g) +
      topSurcharge (eikonalCapProj D H φmax) t_n -
      (k / Real.tan φmax) * volume.real (eikonalRoofProj D H φmax) := by
  have hf : volume (eikonalRoofProj D H φmax) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun _ hp => hp.1)
  obtain ⟨hGG, u, hu⟩ := hEik
  have hr : ∀ᵐ p ∂volume.restrict (eikonalRoofProj D H φmax),
      t_n (eikonalRoofPoint D H φmax p) 2 ≤ Real.sin φmax * (k / Real.tan φmax) := by
    filter_upwards [hu] with p ⟨hnorm, _, ht⟩
    refine (eikonal_roof_vertical_bound hmax hnorm ht).trans_eq ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [(sin_pos_of_mem_Ioo hmax).ne', (cos_pos_of_mem_Ioo hmax).ne']
  have h := eikonal_floor_of_projected_bound (P := fun _ => k / Real.tan φmax)
    hmax hGG hw hb (integrableOn_const hf) hr
  rwa [setIntegral_const, smul_eq_mul, mul_comm (volume.real _)] at h

/-! ## Theorem 5C(i) for a general base, a silo and a trapdoor -/

/-- The weight comparison and both versions of the floor. Here `k` denotes
the effective cohesion. All three integrals use the same maximal angle. -/
structure VariableEikonalFloorBounds (D : Set Vec2) (H φmax k ρmin g : ℝ)
    (ρ : Vec3 → ℝ) (t_n : Vec3 → Vec3) : Prop where
  weight : ρmin * g * (∫ p in D, eikonalHeight D H φmax p) ≤
    ∫ x in eikonalSolid D H φmax, ρ x * g
  actual : bottomForce D H t_n ≥ (∫ x in eikonalSolid D H φmax, ρ x * g) +
    topSurcharge (eikonalCapProj D H φmax) t_n -
    (k / Real.tan φmax) * volume.real (eikonalRoofProj D H φmax)
  uniform : bottomForce D H t_n ≥ ρmin * g * (∫ p in D, eikonalHeight D H φmax p) +
    topSurcharge (eikonalCapProj D H φmax) t_n -
    (k / Real.tan φmax) * volume.real (eikonalRoofProj D H φmax)

variable {ρmax : ℝ}

/-- Heterogeneous eikonal floor for a solid contained in an ambient body.
Density bounds are imposed on the body, and the balance is on the solid. -/
theorem theorem_5C_eikonal_floor
    (hH : 0 ≤ H) (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hsub : eikonalSolid D H φmax ⊆ Ω)
    (hmin : 0 ≤ ρmin) (hg : 0 ≤ g)
    (hρm : AEStronglyMeasurable ρ (volume.restrict Ω))
    (hρ : ∀ᵐ x ∂volume.restrict Ω, ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hEik : HasVariableEikonalRoofRepresentation Ω D H φmax φ c σ
      (fun x => (ρ x * g) • eZ) t_n)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure D H φmax)) :
    VariableEikonalFloorBounds D H φmax (eikonalEffectiveCohesion Ω φ c φmax) ρmin g ρ t_n := by
  obtain ⟨hw, hle⟩ := eikonal_weight_lower_bound hH hmax hD hfin hsub hρm hρ hmin hg
  have h := eikonal_floor_of_variable_density hmax hfin (hEik.effective hmax) hw hb
  exact ⟨hle, h, (sub_le_sub (add_le_add hle le_rfl) le_rfl).trans h⟩

/-- Theorem 5C(i) applied to the silo floor (1B) for any fill height. -/
theorem theorem_5C_silo_eikonal_floor
    (hH : 0 ≤ H) (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hmin : 0 ≤ ρmin) (hg : 0 ≤ g)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (siloDomain D H)))
    (hρ : ∀ᵐ x ∂volume.restrict (siloDomain D H), ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hEik : HasVariableEikonalRoofRepresentation (siloDomain D H) D H φmax φ c σ
      (fun x => (ρ x * g) • eZ) t_n)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure D H φmax)) :
    VariableEikonalFloorBounds D H φmax
      (eikonalEffectiveCohesion (siloDomain D H) φ c φmax) ρmin g ρ t_n :=
  theorem_5C_eikonal_floor hH hmax hD hfin (eikonalSolid_subset_siloDomain D H φmax)
    hmin hg hρm hρ hEik hb

/-- Theorem 5C(i) applied to a trapdoor (5A). The prism above the aperture
is contained in the body. No traction on the sides of that prism is needed. -/
theorem theorem_5C_trapdoor_floor {B : Set Vec2}
    (hH : 0 ≤ H) (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) (hprism : siloDomain B H ⊆ Ω)
    (hmin : 0 ≤ ρmin) (hg : 0 ≤ g)
    (hρm : AEStronglyMeasurable ρ (volume.restrict Ω))
    (hρ : ∀ᵐ x ∂volume.restrict Ω, ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hEik : HasVariableEikonalRoofRepresentation Ω B H φmax φ c σ
      (fun x => (ρ x * g) • eZ) t_n)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure B H φmax)) :
    VariableEikonalFloorBounds B H φmax (eikonalEffectiveCohesion Ω φ c φmax) ρmin g ρ t_n :=
  theorem_5C_eikonal_floor hH hmax hB hfin
    ((eikonalSolid_subset_siloDomain B H φmax).trans hprism) hmin hg hρm hρ hEik hb

/-! ## Deep circular bases and conical hopper outlets -/

/-- Deep circular silo or trapdoor. For a silo take `Ω = siloDomain (disk2 R) H`
and the reflexive inclusion. The cap is null even at the limiting depth.
The last implication is the necessary radius condition for zero load. -/
theorem theorem_5C_disk_floor {R : ℝ}
    (hR : 0 < R) (hmax : 0 < φmax ∧ φmax < Real.pi / 2)
    (hdeep : R / Real.tan φmax ≤ H) (hprism : siloDomain (disk2 R) H ⊆ Ω)
    (hmin : 0 < ρmin) (hg : 0 < g)
    (hρm : AEStronglyMeasurable ρ (volume.restrict Ω))
    (hρ : ∀ᵐ x ∂volume.restrict Ω, ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hEik : HasVariableEikonalRoofRepresentation Ω (disk2 R) H φmax φ c σ
      (fun x => (ρ x * g) • eZ) t_n)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure (disk2 R) H φmax)) :
    let k := eikonalEffectiveCohesion Ω φ c φmax
    let W := ∫ x in eikonalSolid (disk2 R) H φmax, ρ x * g
    ρmin * g * ((1 / 3 : ℝ) * Real.pi * R ^ 3 / Real.tan φmax) ≤ W ∧
    bottomForce (disk2 R) H t_n ≥ W - (k / Real.tan φmax) * (Real.pi * R ^ 2) ∧
    bottomForce (disk2 R) H t_n ≥
      Real.pi * R ^ 2 / Real.tan φmax * ((1 / 3 : ℝ) * ρmin * g * R - k) ∧
    (bottomForce (disk2 R) H t_n = 0 → R ≤ 3 * k / (ρmin * g)) := by
  intro k W
  have ht := tan_pos_of_mem_Ioo hmax
  have hH := (div_nonneg hR.le ht.le).trans hdeep
  have hf : volume (disk2 R) ≠ ⊤ := by
    rw [volume_disk2 hR.le]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hw, ha, hu⟩ := theorem_5C_trapdoor_floor hH hmax (disk2_measurableSet R)
    hf hprism hmin.le hg.le hρm hρ hEik hb
  have hcap : topSurcharge (eikonalCapProj (disk2 R) H φmax) t_n = 0 := by
    unfold topSurcharge
    rw [Measure.restrict_eq_zero.mpr (volume_eikonalCapProj_disk2 hR hmax hdeep)]
    simp
  rw [integral_eikonalHeight_disk2 hR hmax hdeep] at hw hu
  rw [hcap, add_zero, volume_real_eikonalRoofProj_disk2 hR hmax hdeep] at ha hu
  have hd : bottomForce (disk2 R) H t_n ≥
      Real.pi * R ^ 2 / Real.tan φmax * ((1 / 3 : ℝ) * ρmin * g * R - k) := by
    refine le_trans (le_of_eq ?_) hu
    unfold k
    ring
  refine ⟨hw, ha, hd, ?_⟩
  exact (theorem_1B_cohesive_critical_spans hmax (mul_pos hmin hg) hR one_pos hd
    (show (1 : ℝ) ^ 2 / Real.tan φmax * ((1 / 6 : ℝ) * ρmin * g * 1 - k) ≥ _ from le_rfl)).1

/-- Every horizontal slice above a conical outlet contains its disk. -/
lemma outlet_prism_subset_hopperDomain {R1 Z0 α : ℝ}
    (hR1 : 0 < R1) (hout : R1 = hopperRadius Z0 α H)
    (hα : 0 < α ∧ α < Real.pi / 2) :
    siloDomain (disk2 R1) H ⊆ hopperDomain Z0 H α := by
  rintro x ⟨hp, hz, hzH⟩
  have hle : R1 ≤ hopperRadius Z0 α (x 2) := by
    rw [hout]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hzH.le _) (tan_pos_of_mem_Ioo hα).le
  exact ⟨hz, hzH, lt_of_lt_of_le hp (pow_le_pow_left₀ hR1.le hle 2)⟩

/-- Theorem 5C(i) applied to the deep hopper outlet (3). The shift and
density bounds use the full hopper, and the weight uses the inscribed
eikonal solid. The cylindrical case is covered by the circular silo result. -/
theorem theorem_5C_outlet_eikonal_floor {R1 Z0 α : ℝ}
    (hR1 : 0 < R1) (hout : R1 = hopperRadius Z0 α H)
    (hα : 0 < α ∧ α < Real.pi / 2)
    (hmax : 0 < φmax ∧ φmax < Real.pi / 2) (hdeep : R1 / Real.tan φmax ≤ H)
    (hmin : 0 < ρmin) (hg : 0 < g)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (hopperDomain Z0 H α)))
    (hρ : ∀ᵐ x ∂volume.restrict (hopperDomain Z0 H α), ρmin ≤ ρ x ∧ ρ x ≤ ρmax)
    (hEik : HasVariableEikonalRoofRepresentation (hopperDomain Z0 H α) (disk2 R1) H φmax
      φ c σ (fun x => (ρ x * g) • eZ) t_n)
    (hb : Integrable (fun x => t_n x 2) (eikonalBoundaryMeasure (disk2 R1) H φmax)) :
    let k := eikonalEffectiveCohesion (hopperDomain Z0 H α) φ c φmax
    let W := ∫ x in eikonalSolid (disk2 R1) H φmax, ρ x * g
    ρmin * g * ((1 / 3 : ℝ) * Real.pi * R1 ^ 3 / Real.tan φmax) ≤ W ∧
    bottomForce (disk2 R1) H t_n ≥ W - (k / Real.tan φmax) * (Real.pi * R1 ^ 2) ∧
    bottomForce (disk2 R1) H t_n ≥
      Real.pi * R1 ^ 2 / Real.tan φmax * ((1 / 3 : ℝ) * ρmin * g * R1 - k) ∧
    (bottomForce (disk2 R1) H t_n = 0 → R1 ≤ 3 * k / (ρmin * g)) :=
  theorem_5C_disk_floor hR1 hmax hdeep (outlet_prism_subset_hopperDomain hR1 hout hα)
    hmin hg hρm hρ hEik hb

end GranularArching
