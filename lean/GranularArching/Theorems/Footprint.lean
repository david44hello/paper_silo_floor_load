-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Applications
public import GranularArching.Theorems.PressureProfiles

/-!
# Mounds with bare patches on the base

Only the points under positive columns carry basal traction. The solid and its
volume integrals are unchanged when the base is restricted to those columns.
We extend traction by zero to compute the load and moments on the original base.
-/

@[expose] public section

noncomputable section

open scoped Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- The part of the named base covered by the mound. -/
def moundFootprint (B : Set Vec2) (height : Vec2 → ℝ) : Set Vec2 :=
  {p ∈ B | 0 < height p}

/-- Physical boundary area away from the loaded face. -/
def moundFreeArea (B : Set Vec2) (height : Vec2 → ℝ) : Measure Vec3 :=
  (boundaryArea (moundDomain B height)).restrict
    (graphParam (fun _ => 0) '' moundFootprint B height)ᶜ

/-- The basal traction extended by zero, independent of the representative of
the weak trace at points in the bare part of the base. -/
def moundBaseTraction (B : Set Vec2) (height : Vec2 → ℝ) (t : Vec3 → Vec3) : Vec2 → Vec3 :=
  (moundFootprint B height).indicator (fun p => t (mkVec3 p 0))

/-- Downward pressure on the named base, including zero on bare patches. -/
def moundBasePressure (B : Set Vec2) (height : Vec2 → ℝ) (t : Vec3 → Vec3) (p : Vec2) : ℝ :=
  -(moundBaseTraction B height t p 2)

variable {B : Set Vec2} {height : Vec2 → ℝ} {σ : Vec3 → Mat3} {t : Vec3 → Vec3}
    {ρg : Vec3 → ℝ} {R φ c : ℝ}

theorem moundFootprint_subset : moundFootprint B height ⊆ B := fun _ hp => hp.1

theorem moundFootprint_measurableSet (hB : MeasurableSet B) (hc : ContinuousOn height B) :
    MeasurableSet (moundFootprint B height) := by
  obtain ⟨U, ho, he⟩ := continuousOn_iff'.mp hc (Ioi 0) isOpen_Ioi
  change MeasurableSet (B ∩ height ⁻¹' Ioi 0)
  rw [inter_comm, he]
  exact ho.measurableSet.inter hB

theorem moundDomain_footprint :
    moundDomain (moundFootprint B height) height = moundDomain B height := by
  ext x
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.1.trans hx.2.2⟩, hx.2⟩⟩

/-- The surface measure splits at the actual footprint even if a bare patch
has positive planar area. -/
theorem boundaryArea_moundFootprint (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height B) :
    boundaryArea (moundDomain B height) =
      moundBaseMeasure (moundFootprint B height) + moundFreeArea B height := by
  have hs := boundaryArea_moundDomain (f := height) ha (moundFootprint_measurableSet hB hc)
    (fun _ hp => hp.2)
  rw [moundDomain_footprint] at hs
  exact hs

private theorem closure_moundDomain_nonneg :
    closure (moundDomain B height) ⊆ {x : Vec3 | 0 ≤ x 2} :=
  closure_minimal (fun _ hx => hx.2.1.le) (isClosed_le continuous_const (continuous_apply 2))

/-- If the height vanishes at the edge, every boundary point outside the
loaded face lies on the graph. Thus a traction condition just on the graph
suffices, including where the free surface meets the base. -/
theorem moundFreeArea_of_graph (hB : MeasurableSet B) (hc : ContinuousOn height (closure B))
    (hedge : ∀ p ∈ frontier B, height p = 0) (ho : IsOpen (moundDomain B height))
    (hfree : ∀ᵐ x ∂boundaryArea (moundDomain B height), x 2 = height (horiz x) → t x = 0) :
    ∀ᵐ x ∂moundFreeArea B height, t x = 0 := by
  have hh : Continuous horiz := by unfold horiz; fun_prop
  have hcl : closure (moundDomain B height) ⊆
      {x : Vec3 | horiz x ∈ closure B ∧ x 2 ≤ height (horiz x)} :=
    closure_minimal (fun _ hx => ⟨subset_closure hx.1, hx.2.2.le⟩)
      ((isClosed_closure.preimage hh).isClosed_le (continuous_apply 2).continuousOn
        (hc.comp hh.continuousOn (fun _ hx => hx)))
  have hm := (measurableEmbedding_graphParam (measurable_const (a := (0 : ℝ)))).measurableSet_image.mpr
    (moundFootprint_measurableSet hB (hc.mono subset_closure))
  unfold moundFreeArea
  filter_upwards [ae_restrict_mem hm.compl, ae_restrict_of_ae (boundaryArea_supported _),
    ae_restrict_of_ae hfree] with x hout hx ht
  apply ht
  rw [ho.frontier_eq] at hx
  obtain ⟨hp, hle⟩ := hcl hx.1
  refine hle.eq_of_not_lt fun hlt => ?_
  have hz := closure_moundDomain_nonneg hx.1
  have hpos := hz.trans_lt hlt
  have hin : horiz x ∈ B := by
    by_contra hn
    exact hpos.ne' (hedge _ ⟨hp, fun hi => hn (interior_subset hi)⟩)
  have hz0 := hz.eq_of_not_lt fun hz' => hx.2 ⟨hin, hz', hlt⟩
  apply hout
  refine ⟨horiz x, ⟨hin, hpos⟩, ?_⟩
  rw [graphParam, hz0]
  ext i
  fin_cases i <;> rfl

theorem moundBasePressure_of_mem {p : Vec2} (hp : p ∈ moundFootprint B height) :
    moundBasePressure B height t p = -(t (mkVec3 p 0) 2) := by
  rw [moundBasePressure, moundBaseTraction, indicator_of_mem hp]

theorem moundBasePressure_of_height_zero {p : Vec2} (hp : height p = 0) :
    moundBasePressure B height t p = 0 := by
  have hn : p ∉ moundFootprint B height := fun h => h.2.ne' hp
  simp [moundBasePressure, moundBaseTraction, hn]

/-- Contact laws valid at zero traction transfer in both directions. -/
theorem ae_moundBaseTraction_iff (hm : MeasurableSet (moundFootprint B height))
    (P : Vec2 → Vec3 → Prop) (hz : ∀ p, P p 0) :
    (∀ᵐ p ∂volume.restrict B, P p (moundBaseTraction B height t p)) ↔
      ∀ᵐ p ∂volume.restrict (moundFootprint B height), P p (t (mkVec3 p 0)) := by
  constructor
  · intro h
    filter_upwards [ae_restrict_mem hm,
      ae_restrict_of_ae_restrict_of_subset moundFootprint_subset h] with p hp ht
    rwa [moundBaseTraction, indicator_of_mem hp] at ht
  · intro h
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hm).mp h)] with p ht
    by_cases hp : p ∈ moundFootprint B height
    · rw [moundBaseTraction, indicator_of_mem hp]
      exact ht hp
    · rw [moundBaseTraction, indicator_of_notMem hp]
      exact hz p

private theorem moundBasePressure_mul_eq_indicator (w : Vec2 → ℝ) :
    (fun p => w p * moundBasePressure B height t p) =
      (moundFootprint B height).indicator (fun p => w p * -(t (mkVec3 p 0) 2)) := by
  funext p
  by_cases hp : p ∈ moundFootprint B height <;>
    simp [moundBasePressure, moundBaseTraction, hp]

/-- Includes the load with weight one and the radial second moment with
weight `vec2NormSq`. -/
theorem integral_mul_moundBasePressure (hm : MeasurableSet (moundFootprint B height))
    (t : Vec3 → Vec3) (w : Vec2 → ℝ) :
    (∫ p in B, w p * moundBasePressure B height t p) =
      ∫ p in moundFootprint B height, w p * -(t (mkVec3 p 0) 2) := by
  rw [moundBasePressure_mul_eq_indicator, setIntegral_indicator hm,
    inter_eq_self_of_subset_right moundFootprint_subset]

/-- Every continuous weight times the extended pressure is integrable on
the full base, directly from the weak trace. -/
theorem integrableOn_mul_moundBasePressure {b : Vec3 → Vec3} {w : Vec2 → ℝ}
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height B)
    (h : HDivTraction (moundDomain B height) σ b t) (hw : Continuous w) :
    IntegrableOn (fun p => w p * moundBasePressure B height t p) B volume := by
  have hb := h.body (boundaryArea_moundFootprint ha hB hc)
  have hf : siloBotMeasure (moundFootprint B height) 0 ≤
      moundBaseMeasure (moundFootprint B height) + moundFreeArea B height :=
    Measure.le_add_right le_rfl
  rw [moundBasePressure_mul_eq_indicator]
  apply Integrable.integrableOn
  apply IntegrableOn.integrable_indicator _ (moundFootprint_measurableSet hB hc)
  simp_rw [mul_neg]
  exact (hb.flat_integrable hf 2 hw).neg

/-- Testing the vertical balance with the constant one gives the full weight
on the named base, even when part of it is bare. -/
theorem integral_moundBasePressure (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height B)
    (h : HDivTraction (moundDomain B height) σ (fun x => (-(ρg x)) • eZ) t)
    (hfree : ∀ᵐ x ∂moundFreeArea B height, t x = 0) :
    (∫ p in B, moundBasePressure B height t p) = ∫ x in moundDomain B height, ρg x := by
  have hload := integral_mul_moundBasePressure (moundFootprint_measurableSet hB hc) t
    (fun _ => 1)
  simp only [one_mul] at hload
  have hs := boundaryArea_moundFootprint ha hB hc
  have hi := h.trace 2
  have he := h.pairing univ isOpen_univ (subset_univ _) (fun _ => 1) contDiffOn_const 2
  simp [levelGrad, eZ, dotProduct] at he
  rw [hs] at hi he
  have hz : (∫ x, t x 2 ∂moundFreeArea B height) = 0 := by
    rw [← integral_zero Vec3 ℝ (μ := moundFreeArea B height)]
    exact integral_congr_ae (hfree.mono fun _ hx => congrFun hx 2)
  have hf := hi.left_of_add_measure
  rw [integral_add_measure hf hi.right_of_add_measure, hz, add_zero] at he
  unfold moundBaseMeasure at he hf
  rw [integral_map (measurable_mkVec3_const 0).aemeasurable hf.aestronglyMeasurable] at he
  rw [hload, integral_neg, ← he, integral_neg, neg_neg]

/-- The cohesionless yield law implies unilateral contact on the entire
named base for the extended pressure. -/
theorem moundBasePressure_nonneg (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height B)
    (h : HDivTraction (moundDomain B height) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hy : YieldField (moundDomain B height) σ φ 0) :
    ∀ᵐ p ∂volume.restrict B, 0 ≤ moundBasePressure B height t p := by
  have hs := boundaryArea_moundFootprint ha hB hc
  have hz : ∀ᵐ x ∂volume.restrict (moundDomain B height), 0 < x 2 :=
    ae_restrict_of_forall_mem h.openSet.measurableSet fun _ hx => hx.2.1
  have hsurf := (boundaryArea_supported (moundDomain B height)).mono
    (fun _ hx => closure_moundDomain_nonneg (frontier_subset_closure hx))
  rw [hs] at hsurf
  apply (ae_moundBaseTraction_iff (moundFootprint_measurableSet hB hc)
    (fun _ v => 0 ≤ -(v 2)) (by simp)).mpr
  exact (mound_pressure (h.body hs) hφ hz (ae_add_measure_iff.mp hsurf).2 hy.zero).mono
    fun _ hp => hp.1

/-- Cohesionless bracket, strict lower bound and base friction on the original
base. The allowed radius bounds all of `B`. Only the actual footprint is
removed from the free surface, and no contact sign is assumed. -/
theorem continuum_mound_footprint
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height B)
    (h : HDivTraction (moundDomain B height) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in moundDomain B height, ρg x)
    (hR0 : 0 < R) (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hρ : ∀ᵐ x ∂volume.restrict (moundDomain B height), 0 ≤ ρg x)
    (hy : YieldField (moundDomain B height) σ φ 0)
    (hfree : ∀ᵐ x ∂moundFreeArea B height, t x = 0) :
    let A := moundDomain B height
    let W := ∫ x in A, ρg x
    let I := (∫ x in A, vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in A, x 2 ^ 2 * ρg x) / W
    let P := (∫ p in B, vec2NormSq p * moundBasePressure B height t p) / W
    let Z := (∫ x in A, x 2 * ρg x) / W
    let cap := min (R ^ 2) (I + 2 * K_p φ * J)
    (∫ p in B, moundBasePressure B height t p) = W ∧
    (∀ᵐ p ∂volume.restrict B, 0 ≤ moundBasePressure B height t p) ∧
    I + 2 * K_a φ * J ≤ P ∧ P ≤ cap ∧ I < P ∧
    ∀ μbase : ℝ, (∀ᵐ p ∂volume.restrict B,
      vec2Norm (horiz (moundBaseTraction B height t p)) ≤ μbase * moundBasePressure B height t p) →
      0 < 2 * K_a φ * Z / Real.sqrt cap ∧ 2 * K_a φ * Z / Real.sqrt cap ≤ μbase := by
  refine ⟨integral_moundBasePressure ha hB hc h hfree,
    moundBasePressure_nonneg ha hB hc h hφ hy, ?_⟩
  have hm := moundFootprint_measurableSet hB hc
  have hs := boundaryArea_moundFootprint ha hB hc
  rw [← moundDomain_footprint] at h hs hW hρ hy
  have br := continuum_mound h hs hφ hW hm hR0 (fun p hp => hR p hp.1) hρ hy hfree
  rw [moundDomain_footprint] at br
  rw [integral_mul_moundBasePressure hm]
  refine ⟨br.1, br.2.1, br.2.2.1, ?_⟩
  intro μbase hμ
  apply br.2.2.2 μbase
  exact (ae_moundBaseTraction_iff hm (fun _ v => vec2Norm (horiz v) ≤ μbase * -(v 2))
    (by simp [vec2Norm, vec2NormSq, horiz, dotProduct, Fin.sum_univ_two])).mp hμ

/-- Cohesive bracket on the original base. Unilateral contact is used only
for the additional truncation to the interval from zero to `R ^ 2`. -/
theorem continuum_mound_cohesive_footprint
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height B)
    (h : HDivTraction (moundDomain B height) σ (fun x => (-(ρg x)) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hW : 0 < ∫ x in moundDomain B height, ρg x)
    (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hy : YieldField (moundDomain B height) σ φ c)
    (hfree : ∀ᵐ x ∂moundFreeArea B height, t x = 0) :
    let A := moundDomain B height
    let W := ∫ x in A, ρg x
    let I := (∫ x in A, vec2NormSq (horiz x) * ρg x) / W
    let J := (∫ x in A, x 2 ^ 2 * ρg x) / W
    let P := (∫ p in B, vec2NormSq p * moundBasePressure B height t p) / W
    let Z := (∫ x in A, x 2) / W
    let lo := I + 2 * K_a φ * J - 8 * c * Real.sqrt (K_a φ) * Z
    let hi := I + 2 * K_p φ * J + 8 * c * Real.sqrt (K_p φ) * Z
    (∫ p in B, moundBasePressure B height t p) = W ∧ lo ≤ P ∧ P ≤ hi ∧
    ((∀ᵐ p ∂volume.restrict B, 0 ≤ moundBasePressure B height t p) →
      max 0 lo ≤ P ∧ P ≤ min (R ^ 2) hi) := by
  refine ⟨integral_moundBasePressure ha hB hc h hfree, ?_⟩
  have hm := moundFootprint_measurableSet hB hc
  have hs := boundaryArea_moundFootprint ha hB hc
  rw [← moundDomain_footprint] at h hs hW hy
  have br := continuum_mound_cohesive (R := R) h hs hφ hW hm (fun p hp => hR p hp.1) hy hfree
  rw [moundDomain_footprint] at br
  rw [integral_mul_moundBasePressure hm]
  refine ⟨br.1, br.2.1, fun hn => br.2.2 ?_⟩
  exact (ae_moundBaseTraction_iff hm (fun _ v => 0 ≤ -(v 2)) (by simp)).mp hn

/-- With constant positive weight density, a nonzero nonnegative height
gives positive weight. The hydrostatic comparator uses all of `B`. -/
private theorem mound_uniform_weights {γ : ℝ} (hB : MeasurableSet B)
    (hh : ∀ p ∈ B, 0 ≤ height p) (hne : ∃ p ∈ B, height p ≠ 0) (hγ : 0 < γ)
    (h : HDivTraction (moundDomain B height) σ (fun _ => (-γ) • eZ) t) :
    let A := moundDomain B height
    let W := γ * volume.real A
    0 < (∫ _ in A, γ) ∧ (∫ _ in A, γ) = W ∧ (∫ p in B, γ * height p) = W ∧
    (∫ p in B, vec2NormSq p * (γ * height p)) / W =
      (∫ x in A, vec2NormSq (horiz x)) / volume.real A := by
  obtain ⟨p, hp, hne⟩ := hne
  have hΩ := moundDomain_nonempty_iff.mpr ⟨p, hp, (hh p hp).lt_of_ne hne.symm⟩
  obtain ⟨_, hW, _, hload, hI⟩ :=
    mound_hydrostatic_moments hB h.openSet h.bounded hΩ hh hγ
  have hw : (∫ _ in moundDomain B height, γ) = γ * volume.real (moundDomain B height) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact ⟨hw.symm ▸ hW, hw, hload, hI⟩

/-- The cohesionless law for a nontrivial, continuous, nonnegative mound
with uniform weight density `γ` and free traction on the graph. The actual
and hydrostatic loads agree on `B`, but their radial second moments differ. -/
theorem continuum_mound_footprint_uniform {γ : ℝ}
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height (closure B))
    (hedge : ∀ p ∈ frontier B, height p = 0)
    (hh : ∀ p ∈ B, 0 ≤ height p) (hne : ∃ p ∈ B, height p ≠ 0) (hγ : 0 < γ)
    (h : HDivTraction (moundDomain B height) σ (fun _ => (-γ) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hR0 : 0 < R) (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hy : YieldField (moundDomain B height) σ φ 0)
    (hfree : ∀ᵐ x ∂boundaryArea (moundDomain B height), x 2 = height (horiz x) → t x = 0) :
    let A := moundDomain B height
    let V := volume.real A
    let W := γ * V
    let I := (∫ x in A, vec2NormSq (horiz x)) / V
    let J := (∫ x in A, x 2 ^ 2) / V
    let Z := (∫ x in A, x 2) / V
    let P := (∫ p in B, vec2NormSq p * moundBasePressure B height t p) / W
    let cap := min (R ^ 2) (I + 2 * K_p φ * J)
    0 < W ∧ (∫ p in B, moundBasePressure B height t p) = W ∧
    (∫ p in B, γ * height p) = W ∧
    (∀ᵐ p ∂volume.restrict B, 0 ≤ moundBasePressure B height t p) ∧
    I + 2 * K_a φ * J ≤ P ∧ P ≤ cap ∧ I < P ∧
    (∫ p in B, vec2NormSq p * (γ * height p)) / W = I ∧
    ¬ (∀ᵐ p ∂volume.restrict B, moundBasePressure B height t p = γ * height p) ∧
    ∀ μbase : ℝ, (∀ᵐ p ∂volume.restrict B,
      vec2Norm (horiz (moundBaseTraction B height t p)) ≤ μbase * moundBasePressure B height t p) →
      0 < 2 * K_a φ * Z / Real.sqrt cap ∧ 2 * K_a φ * Z / Real.sqrt cap ≤ μbase := by
  intro A V W I J Z P cap
  obtain ⟨hW, hw, hload, hI⟩ := mound_uniform_weights hB hh hne hγ h
  have br := continuum_mound_footprint (ρg := fun _ => γ) ha hB (hc.mono subset_closure) h hφ
    hW hR0 hR (ae_of_all _ fun _ => hγ.le) hy (moundFreeArea_of_graph hB hc hedge h.openSet hfree)
  dsimp only at br
  rw [setIntegral_const, smul_eq_mul] at br
  simp only [integral_mul_const, mul_div_mul_right _ _ hγ.ne'] at br
  rw [mul_comm (volume.real _) γ] at br
  obtain ⟨hP, hn, hlo, hhi, hlt, hμ⟩ := br
  refine ⟨hW.trans_eq hw, hP, hload, hn, hlo, hhi, hlt, hI, ?_, hμ⟩
  intro he
  apply (hI.trans_lt hlt).ne'
  exact congrArg (fun a => a / W) (integral_congr_ae
    (he.mono fun p hp => congrArg (vec2NormSq p * ·) hp))

/-- The cohesive law in geometric moments, with the same free graph and
original radius. The two-sided material bound holds before imposing contact. -/
theorem continuum_mound_cohesive_footprint_uniform {γ : ℝ}
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hB : MeasurableSet B) (hc : ContinuousOn height (closure B))
    (hedge : ∀ p ∈ frontier B, height p = 0)
    (hh : ∀ p ∈ B, 0 ≤ height p) (hne : ∃ p ∈ B, height p ≠ 0) (hγ : 0 < γ)
    (h : HDivTraction (moundDomain B height) σ (fun _ => (-γ) • eZ) t)
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hR : ∀ p ∈ B, vec2NormSq p ≤ R ^ 2)
    (hy : YieldField (moundDomain B height) σ φ c)
    (hfree : ∀ᵐ x ∂boundaryArea (moundDomain B height), x 2 = height (horiz x) → t x = 0) :
    let A := moundDomain B height
    let V := volume.real A
    let W := γ * V
    let I := (∫ x in A, vec2NormSq (horiz x)) / V
    let J := (∫ x in A, x 2 ^ 2) / V
    let Z := (∫ x in A, x 2) / V
    let P := (∫ p in B, vec2NormSq p * moundBasePressure B height t p) / W
    let lo := I + 2 * K_a φ * J - 8 * c * Real.sqrt (K_a φ) * (Z / γ)
    let hi := I + 2 * K_p φ * J + 8 * c * Real.sqrt (K_p φ) * (Z / γ)
    0 < W ∧ (∫ p in B, moundBasePressure B height t p) = W ∧
    (∫ p in B, γ * height p) = W ∧ lo ≤ P ∧ P ≤ hi ∧
    ((∀ᵐ p ∂volume.restrict B, 0 ≤ moundBasePressure B height t p) →
      max 0 lo ≤ P ∧ P ≤ min (R ^ 2) hi) := by
  obtain ⟨hW, hw, hload, _⟩ := mound_uniform_weights hB hh hne hγ h
  have br := continuum_mound_cohesive_footprint (ρg := fun _ => γ) ha hB (hc.mono subset_closure)
    h hφ hW hR hy (moundFreeArea_of_graph hB hc hedge h.openSet hfree)
  dsimp only at br
  rw [setIntegral_const, smul_eq_mul] at br
  simp only [integral_mul_const, mul_div_mul_right _ _ hγ.ne'] at br
  rw [← div_div (∫ x in moundDomain B height, x 2), mul_comm (volume.real _) γ] at br
  exact ⟨hW.trans_eq hw, br.1, hload, br.2⟩

end GranularArching
