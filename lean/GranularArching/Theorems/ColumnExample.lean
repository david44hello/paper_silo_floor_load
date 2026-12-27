-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SiloBounds
public import GranularArching.Theorems.Witnesses

/-!
# A hydrostatic column in a square silo

Center the unit square so that its support function is positive on all four
walls. Translate the cube balance and test it with pressure times velocity.
The product rule then supplies a constant vertical body force.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set

namespace GranularArching.ColumnExample

/-! ## Translation of volume and boundary area -/

/-- Open unit square centered at the origin. -/
def square : Set Vec2 := univ.pi fun _ => Ioo (-1 / 2 : ℝ) (1 / 2)

def offset₂ : Vec2 := fun _ => -1 / 2
def offset : Vec3 := horizVec3 offset₂
abbrev sideLength : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
def sideX (s t : ℝ) : Vec2 := offset₂ + ![s, t]
def sideY (s t : ℝ) : Vec2 := offset₂ + ![t, s]

/-- Arclength on the four open sides. Endpoints have zero length. -/
def perimeter : Measure Vec2 :=
  sideLength.map (sideX 1) + sideLength.map (sideX 0) +
  sideLength.map (sideY 1) + sideLength.map (sideY 0)

theorem measurable_square : MeasurableSet square :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem area : volume square = 1 := by
  rw [square, volume_pi_pi]
  norm_num [Real.volume_Ioo, Fin.prod_univ_two]

private theorem shift_mem (p : Vec2) : offset₂ + p ∈ square ↔ p ∈ unitSquare := by
  simp only [square, unitSquare, mem_pi, mem_univ, true_imp_iff, Pi.add_apply, offset₂, mem_Ioo]
  apply forall_congr'
  intro i
  constructor <;> intro h <;> constructor <;> linarith

private theorem shift_domain :
    (offset + ·) ⁻¹' siloDomain square 1 = siloDomain unitSquare 1 := by
  ext x
  have he : horiz (offset + x) = offset₂ + horiz x := by ext i; fin_cases i <;> rfl
  simp only [mem_preimage, siloDomain, mem_ofPred_eq, he, shift_mem, Pi.add_apply]
  change _ ∧ 0 < 0 + x 2 ∧ 0 + x 2 < 1 ↔ _
  simp

private theorem shift_volume :
    MeasurePreserving (offset + ·) (volume.restrict (siloDomain unitSquare 1))
      (volume.restrict (siloDomain square 1)) := by
  rw [← shift_domain]
  exact (measurePreserving_add_left volume offset).restrict_preimage_emb
    (measurableEmbedding_addLeft offset) _

private theorem shift_face (s : ℝ) :
    (cubeFaceMeasure 2 s).map (offset + ·) = siloBotMeasure square s := by
  have hp := (measurePreserving_add_left volume offset₂).restrict_preimage measurable_square
  rw [show (offset₂ + ·) ⁻¹' square = unitSquare from Set.ext shift_mem] at hp
  have he : (fun p : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 s p) =
      (fun p => mkVec3 p s) := by ext p i; fin_cases i <;> rfl
  rw [cubeFaceMeasure, he, siloBotMeasure, ← hp.map_eq,
    Measure.map_map (measurable_mkVec3_const s) hp.measurable,
    Measure.map_map (by fun_prop) (measurable_mkVec3_const s)]
  congr 1
  ext p i
  fin_cases i <;> simp [mkVec3, offset, horizVec3]

private theorem square_product :
    (volume.restrict unitSquare).map MeasurableEquiv.finTwoArrow = sideLength.prod sideLength := by
  have he : MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      unitSquare := by
    ext x
    exact (Fin.forall_fin_two (p := fun i => x i ∈ Ioo (0 : ℝ) 1)).symm.trans
      (by simp only [unitSquare, mem_pi, mem_univ, true_imp_iff])
  unfold sideLength
  rw [Measure.prod_restrict, ← he]
  exact ((volume_preserving_finTwoArrow ℝ).restrict_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding _).map_eq

private theorem shift_side (k : Fin 3) (s : ℝ) (f : ℝ → Vec2) (hf : Measurable f)
    (he : ∀ p : Vec2, offset + Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s p =
      mkVec3 (f (p 0)) (p 1)) :
    (cubeFaceMeasure k s).map (offset + ·) = siloWallMeasure (sideLength.map f) 1 := by
  have hm : Measurable (fun p : Vec2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s p) :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have hprod : (sideLength.map f).prod sideLength =
      (sideLength.prod sideLength).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map sideLength sideLength hf measurable_id
  change _ = ((sideLength.map f).prod sideLength).map (fun pz => mkVec3 pz.1 pz.2)
  rw [cubeFaceMeasure, Measure.map_map (by fun_prop) hm, hprod,
    Measure.map_map measurable_mkVec3_prod (hf.prodMap measurable_id), ← square_product,
    Measure.map_map (measurable_mkVec3_prod.comp (hf.prodMap measurable_id))
      MeasurableEquiv.finTwoArrow.measurable]
  exact congrArg (fun g => (volume.restrict unitSquare).map g) (funext he)

private theorem shift_boundary :
    unitCubeBoundaryMeasure.map (offset + ·) = siloBoundaryMeasure square perimeter 1 := by
  have hx (s : ℝ) : (cubeFaceMeasure 0 s).map (offset + ·) =
      siloWallMeasure (sideLength.map (sideX s)) 1 := by
    apply shift_side _ _ _ (by unfold sideX; fun_prop)
    intro p
    ext i
    fin_cases i <;> first | rfl | exact zero_add _
  have hy (s : ℝ) : (cubeFaceMeasure 1 s).map (offset + ·) =
      siloWallMeasure (sideLength.map (sideY s)) 1 := by
    apply shift_side _ _ _ (by unfold sideY; fun_prop)
    intro p
    ext i
    fin_cases i <;> first | rfl | exact zero_add _
  have ha (m n : Measure Vec2) [SFinite m] [SFinite n] :
      siloWallMeasure (m + n) 1 = siloWallMeasure m 1 + siloWallMeasure n 1 := by
    rw [siloWallMeasure, Measure.add_prod, Measure.map_add _ _ measurable_mkVec3_prod]
    rfl
  simp only [unitCubeBoundaryMeasure, Measure.map_add _ _ (measurable_const_add offset),
    hx, hy, shift_face, siloBoundaryMeasure, perimeter, ha]
  change _ = siloBotMeasure square 0 + _ + _
  ac_rfl

/-! ## Weak balance and integrability -/

/-- Pressure at depth `x 2`, with surcharge `P` and specific weight `w = ρg`. -/
def pressure (P w : ℝ) (x : Vec3) : ℝ := P + w * x 2

def stress (P w : ℝ) (x : Vec3) : Mat3 := pressure P w x • (1 : Mat3)

def traction (P w : ℝ) (x : Vec3) : Vec3 :=
  pressure P w x • cubeOutwardNormal (x - offset)

private theorem measurable_domain {D : Set Vec2} (hD : MeasurableSet D) :
    MeasurableSet (siloDomain D 1) :=
  (hD.preimage (show Measurable horiz by unfold horiz; fun_prop)).inter
    (measurableSet_Ioo.preimage (measurable_pi_apply 2))

private theorem weighted_gradient (P w : ℝ) {U : Set Vec3} {v : Vec3 → Vec3}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) {x : Vec3} (hx : offset + x ∈ U) :
    frobInner (gradVec (fun y => pressure P w (offset + y) • v (offset + y)) x) 1 =
      dotProduct (v (offset + x)) (w • eZ) +
        frobInner (gradVec v (offset + x)) (stress P w (offset + x)) := by
  have hd (i : Fin 3) :
      gradVec (fun y => pressure P w (offset + y) • v (offset + y)) x i i =
        pressure P w (offset + x) * gradVec v (offset + x) i i +
        v (offset + x) i * (w * (Pi.single i (1 : ℝ) : Vec3) 2) := by
    have hvi : ContDiffOn ℝ 1 (fun z => v z i) U := (contDiff_coord i).comp_contDiffOn hv
    have h1 := ((hasFDerivAt_coord 2 (offset + x)).const_mul w).const_add P
    have h2 := h1.mul ((hvi.differentiableOn one_ne_zero _ hx).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt
    change fderiv ℝ (fun y => (pressure P w * (fun z => v z i)) (offset + y)) x
      (Pi.single i 1) = _
    rw [fderiv_comp_add_left]
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (Pi.single i 1)) h2.fderiv
  simp [stress, frobInner, dotProduct, Fin.sum_univ_three, hd, eZ]
  ring

/-- The pressure gradient supplies the whole body force. The equation holds
for tests on arbitrary open neighborhoods of the closed silo. -/
theorem balance (P w : ℝ) :
    SatisfiesGaussGreen (siloDomain square 1) (siloBoundaryMeasure square perimeter 1)
      (stress P w) (fun _ => w • eZ) (traction P w) := by
  intro U v hU hsub hv hb hs ht
  let u := fun y => pressure P w (offset + y) • v (offset + y)
  have hc : Continuous (offset + ·) := by fun_prop
  have hm : MapsTo (offset + ·) (siloDomain unitSquare 1) (siloDomain square 1) := by
    rw [← shift_domain]
    exact mapsTo_preimage _ _
  have hsub' : closure (siloDomain unitSquare 1) ⊆ (offset + ·) ⁻¹' U :=
    fun _ hx => hsub (hm.closure hc hx)
  have hu : ContDiffOn ℝ 1 u ((offset + ·) ⁻¹' U) := by
    exact (show ContDiff ℝ 1 (fun y => pressure P w (offset + y)) by
      unfold pressure; fun_prop).contDiffOn.smul (hv.comp (by fun_prop) (mapsTo_preimage _ _))
  have hvol : (fun x => frobInner (gradVec u x) 1) =ᵐ[volume.restrict (siloDomain unitSquare 1)]
      (fun x => dotProduct (v x) (w • eZ) + frobInner (gradVec v x) (stress P w x)) ∘
        (offset + ·) := by
    filter_upwards [ae_restrict_mem (measurable_domain (D := unitSquare)
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))] with x hx
    exact weighted_gradient P w hU hv (hsub' (subset_closure hx))
  have hbdy : (fun x => dotProduct (u x) (cubeOutwardNormal x)) =
      (fun x => dotProduct (v x) (traction P w x)) ∘ (offset + ·) := by
    ext x
    simp [u, traction, smul_dotProduct, dotProduct_smul]
  have hsurf : MeasurePreserving (offset + ·) unitCubeBoundaryMeasure
      (siloBoundaryMeasure square perimeter 1) := ⟨hc.measurable, shift_boundary⟩
  have hgg : SatisfiesGaussGreen (siloDomain unitSquare 1) unitCubeBoundaryMeasure
      (fun _ => 1) (fun _ => 0) cubeOutwardNormal := by
    have hφ : 0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 := by
      constructor <;> linarith [Real.pi_pos]
    simpa using (witness_cube_gauss_green hφ (zero_lt_one : (0 : ℝ) < 1)).1
  have he := hgg _ u (hU.preimage hc) hsub' hu (by simp)
    ((shift_volume.integrable_comp_of_integrable (hb.add hs)).congr hvol.symm)
    (by rw [hbdy]; exact hsurf.integrable_comp_of_integrable ht)
  rw [integral_congr_ae hvol, hbdy] at he
  simp only [dotProduct_zero, integral_zero, zero_add, Function.comp_apply] at he
  rw [← integral_add hb hs, ← shift_volume.integral_comp (measurableEmbedding_addLeft offset),
    ← hsurf.integral_comp (measurableEmbedding_addLeft offset)]
  exact he

private def Edge (p : Vec2) : Prop :=
  (p 0 = 1 / 2 ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) ∨
  (p 0 = -1 / 2 ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) ∨
  (p 1 = 1 / 2 ∧ p 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) ∨
  (p 1 = -1 / 2 ∧ p 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2))

private theorem edge_ae : ∀ᵐ p ∂perimeter, Edge p := by
  have hm (i j : Fin 2) (s : ℝ) :
      MeasurableSet {p : Vec2 | p i = s ∧ p j ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} :=
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet.inter
      (measurableSet_Ioo.preimage (measurable_pi_apply j))
  have hE : MeasurableSet {p | Edge p} :=
    (hm 0 1 _).union ((hm 0 1 _).union ((hm 1 0 _).union (hm 1 0 _)))
  have hx (s : ℝ) : Measurable (sideX s) := by unfold sideX; fun_prop
  have hy (s : ℝ) : Measurable (sideY s) := by unfold sideY; fun_prop
  have ha : ∀ᵐ t ∂sideLength, -1 / 2 + t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    constructor <;> linarith [ht.1, ht.2]
  simp only [perimeter, ae_add_measure_iff, ae_map_iff (hx _).aemeasurable hE,
    ae_map_iff (hy _).aemeasurable hE]
  refine ⟨⟨⟨ha.mono fun t ht => Or.inl ⟨?_,ht⟩,
    ha.mono fun t ht => Or.inr (Or.inl ⟨?_,ht⟩)⟩,
    ha.mono fun t ht => Or.inr (Or.inr (Or.inl ⟨?_,ht⟩))⟩,
    ha.mono fun t ht => Or.inr (Or.inr (Or.inr ⟨?_,ht⟩))⟩ <;>
    norm_num [sideX, sideY, offset₂]

private def box : Set Vec3 := Icc ![-1 / 2, -1 / 2, 0] ![1 / 2, 1 / 2, 1]

private theorem box_compact : IsCompact box := isCompact_Icc

private theorem in_box {p : Vec2} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (h0 : p 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (h1 : p 1 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    mkVec3 p z ∈ box := by
  constructor
  · intro i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact hz.1
  · intro i
    fin_cases i
    · exact h0.2
    · exact h1.2
    · exact hz.2

private theorem inside_box : siloDomain square 1 ⊆ box := by
  intro x hx
  have he : mkVec3 (horiz x) (x 2) = x := by ext i; fin_cases i <;> rfl
  exact he ▸ in_box (p := horiz x) (z := x 2) ⟨hx.2.1.le,hx.2.2.le⟩
    (Ioo_subset_Icc_self (hx.1 0 (mem_univ _))) (Ioo_subset_Icc_self (hx.1 1 (mem_univ _)))

private theorem boundary_box : ∀ᵐ x ∂siloBoundaryMeasure square perimeter 1, x ∈ box := by
  have hm : MeasurableSet {x | x ∈ box} := box_compact.measurableSet
  rw [siloBoundaryMeasure, ae_add_measure_iff, ae_add_measure_iff, siloTopMeasure, siloBotMeasure,
    siloWallMeasure, ae_map_iff (measurable_mkVec3_const 0).aemeasurable hm,
    ae_map_iff (measurable_mkVec3_const 1).aemeasurable hm,
    ae_map_iff measurable_mkVec3_prod.aemeasurable hm]
  have flat {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ p ∂volume.restrict square, mkVec3 p z ∈ box :=
    ae_restrict_of_forall_mem measurable_square fun _ hp => in_box hz
      (Ioo_subset_Icc_self (hp 0 (mem_univ _))) (Ioo_subset_Icc_self (hp 1 (mem_univ _)))
  refine ⟨⟨flat ⟨le_rfl,zero_le_one⟩,flat ⟨zero_le_one,le_rfl⟩⟩, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae edge_ae,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with pz hp hz
  apply in_box (Ioo_subset_Icc_self hz)
  all_goals
    rcases hp with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ <;>
      first | exact Ioo_subset_Icc_self h' | rw [h]; norm_num

private theorem surface_finite : IsFiniteMeasure (siloBoundaryMeasure square perimeter 1) := by
  let : IsFiniteMeasure (volume.restrict square) := isFiniteMeasure_restrict.mpr (by simp [area])
  unfold siloBoundaryMeasure siloTopMeasure siloBotMeasure siloWallMeasure perimeter
  infer_instance

private theorem normal_integrable (i : Fin 3) :
    Integrable (fun x => cubeOutwardNormal (x - offset) i)
      (siloBoundaryMeasure square perimeter 1) := by
  let := surface_finite
  have hm : Measurable cubeOutwardNormal := by
    unfold cubeOutwardNormal
    repeat' first
      | exact measurable_const
      | apply Measurable.ite (isClosed_eq (continuous_apply _) continuous_const).measurableSet
  refine Integrable.of_bound ((measurable_pi_apply i).comp
    (hm.comp (measurable_id.sub measurable_const))).aestronglyMeasurable 1 ?_
  filter_upwards with x
  change ‖cubeOutwardNormal (x - offset) i‖ ≤ 1
  unfold cubeOutwardNormal
  split_ifs <;> fin_cases i <;> simp [eX, eY, eZ]

/-- A finite weak body with continuous interior stress and piecewise smooth traction. -/
theorem body (P w : ℝ) :
    Body (siloDomain square 1) (siloBoundaryMeasure square perimeter 1)
      (stress P w) (fun _ => w • eZ) (traction P w) := by
  have hc : Continuous (pressure P w) := by unfold pressure; fun_prop
  refine ⟨surface_finite, ⟨box, box_compact,
    ae_restrict_of_forall_mem (measurable_domain measurable_square) fun _ hx => inside_box hx,
    boundary_box⟩, ?_, ?_, ?_, balance P w⟩
  · intro i j
    exact ((hc.mul (continuous_const (y := (1 : Mat3) i j))).continuousOn.integrableOn_compact
      box_compact).mono_set inside_box
  · intro i
    exact (continuous_const.continuousOn.integrableOn_compact box_compact).mono_set inside_box
  · intro i
    exact integrable_of_compact_weight box_compact boundary_box hc (normal_integrable i)

/-! ## Interior compression and horizontal faces -/

variable {P w φ : ℝ}

/-- Even with a free top, every interior point is strictly compressed. -/
theorem admissible (hφ : 0 < φ ∧ φ < Real.pi / 2) (hP : 0 ≤ P) (hw : 0 < w)
    {x : Vec3} (hx : x ∈ siloDomain square 1) :
    InMohrCoulombZero φ (stress P w x) ∧ stress P w x ≠ 0 :=
  witness_isotropic_mem_mc hφ (add_pos_of_nonneg_of_pos hP (mul_pos hw hx.2.1))

private theorem cone (hφ : 0 < φ ∧ φ < Real.pi / 2) (hP : 0 ≤ P) (hw : 0 < w) :
    ∀ᵐ x ∂volume.restrict (siloDomain square 1), InMohrCoulombZero φ (stress P w x) :=
  ae_restrict_of_forall_mem (measurable_domain measurable_square)
    fun _ hx => (admissible hφ hP hw hx).1

/-- Transmission on both horizontal faces, with opposite outward normals. -/
theorem horizontal (hφ : 0 < φ ∧ φ < Real.pi / 2) (hP : 0 ≤ P) (hw : 0 < w) :
    let t := traction P w
    ∀ᵐ p ∂volume.restrict square,
      (0 ≤ t (mkVec3 p 1) 2 ∧ vec2Norm (horiz (t (mkVec3 p 1))) ≤
        t (mkVec3 p 1) 2 * Real.tan φ) ∧
      (0 ≤ -t (mkVec3 p 0) 2 ∧ vec2Norm (horiz (t (mkVec3 p 0))) ≤
        -t (mkVec3 p 0) 2 * Real.tan φ) := by
  have h := body P w
  let _ := h.finite
  have hi := ae_restrict_mem (μ := volume) (measurable_domain measurable_square)
  have hb : siloBotMeasure square 1 ≤ siloBoundaryMeasure square perimeter 1 :=
    Measure.le_add_right (Measure.le_add_left le_rfl)
  have ht : siloBotMeasure square 0 ≤ siloBoundaryMeasure square perimeter 1 :=
    Measure.le_add_right (Measure.le_add_right le_rfl)
  have bot := trace_horizontal (a := 1) (by simp) hb
    (hi.mono fun _ hx => by simpa [sub_neg] using hx.2.2)
    (boundary_box.mono fun x hx => by simpa [sub_nonpos] using (show x 2 ≤ 1 from hx.2 2))
    hφ h.gg h.tests (cone hφ hP hw)
  have top := trace_horizontal (a := -1) (by norm_num) ht
    (hi.mono fun _ hx => by simpa using hx.2.1)
    (boundary_box.mono fun x hx => by simpa using (show 0 ≤ x 2 from hx.1 2))
    hφ h.gg h.tests (cone hφ hP hw)
  simpa using bot.and top

private theorem flat_traction (P w : ℝ) {p : Vec2} (hp : p ∈ square) :
    traction P w (mkVec3 p 0) = P • -eZ ∧
    traction P w (mkVec3 p 1) = (P + w) • eZ := by
  have h0 (i : Fin 2) : p i - -1 / 2 ≠ 0 := by
    linarith [(hp i (mem_univ _)).1]
  have h1 (i : Fin 2) : p i - -1 / 2 ≠ 1 := by
    linarith [(hp i (mem_univ _)).2]
  simp [traction, pressure, cubeOutwardNormal, mkVec3, offset, horizVec3, offset₂, h0, h1]

/-- Both loads and both horizontal moments are exact. -/
theorem loads (P w : ℝ) :
    topSurcharge square (traction P w) = P ∧ bottomForce square 1 (traction P w) = P + w ∧
    topMoment square (traction P w) = 0 ∧ bottomMoment square 1 (traction P w) = 0 := by
  have ha : volume.real square = 1 := by simp [Measure.real, area]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [topSurcharge, setIntegral_congr_fun measurable_square
      (g := fun _ => P) (fun _ hp => by simp [(flat_traction P w hp).1, eZ])]
    simp [ha]
  · rw [bottomForce, setIntegral_congr_fun measurable_square
      (g := fun _ => P + w) (fun _ hp => by simp [(flat_traction P w hp).2, eZ])]
    simp [ha]
  · rw [topMoment, setIntegral_congr_fun measurable_square (g := fun _ => (0 : ℝ))
      (fun _ hp => by simp [(flat_traction P w hp).1, eZ, horiz, dotProduct, Fin.sum_univ_two])]
    simp
  · rw [bottomMoment, setIntegral_congr_fun measurable_square (g := fun _ => (0 : ℝ))
      (fun _ hp => by simp [(flat_traction P w hp).2, eZ, horiz, dotProduct, Fin.sum_univ_two])]
    simp

theorem floor_friction (hP : 0 ≤ P) (hw : 0 < w) {μb : ℝ} (hb : 0 ≤ μb) :
    ∀ᵐ p ∂volume.restrict square,
      vec2Norm (horiz (traction P w (mkVec3 p 1))) ≤ μb * traction P w (mkVec3 p 1) 2 := by
  filter_upwards [ae_restrict_mem measurable_square] with p hp
  simpa [(flat_traction P w hp).2, eZ, horiz, vec2Norm, vec2NormSq, dotProduct, Fin.sum_univ_two]
    using mul_nonneg hb (add_nonneg hP hw.le)

/-! ## Supporting charts and lateral traction -/

/-- Outward normal on the open sides. Values at vertices do not enter the wall law. -/
def normal (p : Vec2) : Vec2 :=
  if p 0 = 1 / 2 then ![1, 0] else if p 0 = -1 / 2 then ![-1, 0]
  else if p 1 = 1 / 2 then ![0, 1] else if p 1 = -1 / 2 then ![0, -1] else 0

private abbrev Chart :=
  SupportingChart (siloDomain square 1) (siloBoundaryMeasure square perimeter 1)

private def sideChart (k : Fin 3) (a : ℝ) (hk : k = 0 ∨ k = 1) (ha : a = 1 ∨ a = -1) :
    Chart where
  s x := a * x k - 1 / 2
  n _ := a • Pi.single k 1
  w _ := 1
  hs := by fun_prop
  hn := contDiff_const
  hw := contDiff_const
  hw0 _ := zero_le_one
  inside := by
    filter_upwards [ae_restrict_mem (measurable_domain measurable_square)] with x hx
    have hi : x k ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rcases hk with rfl | rfl
      · exact hx.1 0 (mem_univ _)
      · exact hx.1 1 (mem_univ _)
    rcases ha with rfl | rfl <;> linarith [hi.1, hi.2]
  outside := by
    filter_upwards [boundary_box] with x hx
    have ho : x k ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rcases hk with rfl | rfl
      · exact ⟨hx.1 0,hx.2 0⟩
      · exact ⟨hx.1 1,hx.2 1⟩
    rcases ha with rfl | rfl <;> linarith [ho.1, ho.2]
  unit := by
    intro x _
    rcases ha with rfl | rfl <;> simp [vec3NormSq]
  gradient := by
    filter_upwards with x
    intro _
    refine ⟨1, zero_le_one, ?_⟩
    ext j
    rw [levelGrad, (((hasFDerivAt_coord k x).const_mul a).sub_const (1 / 2)).fderiv, one_smul]
    change a * ((Pi.single j 1 : Vec3) k) = a * ((Pi.single k 1 : Vec3) j)
    simp [Pi.single_apply, eq_comm]

private def chart : ℕ → Chart
  | 0 => sideChart 0 1 (Or.inl rfl) (Or.inl rfl)
  | 1 => sideChart 0 (-1) (Or.inl rfl) (Or.inr rfl)
  | 2 => sideChart 1 1 (Or.inr rfl) (Or.inl rfl)
  | _ => sideChart 1 (-1) (Or.inr rfl) (Or.inr rfl)

private theorem side_normals {p : Vec2} (hp : Edge p) :
    (p 0 = 1 / 2 ∧ normal p = ![1, 0] ∧ |p 1| ≤ 1 / 2) ∨
    (p 0 = -1 / 2 ∧ normal p = ![-1, 0] ∧ |p 1| ≤ 1 / 2) ∨
    (p 1 = 1 / 2 ∧ normal p = ![0, 1] ∧ |p 0| ≤ 1 / 2) ∨
    (p 1 = -1 / 2 ∧ normal p = ![0, -1] ∧ |p 0| ≤ 1 / 2) := by
  have h {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : |x| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hx.1],hx.2.le⟩
  rcases hp with ⟨he,hi⟩ | ⟨he,hi⟩ | ⟨he,hi⟩ | ⟨he,hi⟩
  · exact Or.inl ⟨he, by simp [normal, he], h hi⟩
  · exact Or.inr (Or.inl ⟨he, by norm_num [normal, he], h hi⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨he, ?_, h hi⟩))
    rw [normal, ite_eq_right hi.2.ne, ite_eq_right hi.1.ne', ite_eq_left he]
  · refine Or.inr (Or.inr (Or.inr ⟨he, ?_, h hi⟩))
    rw [normal, ite_eq_right hi.2.ne, ite_eq_right hi.1.ne',
      ite_eq_right (show p 1 ≠ 1 / 2 by linarith), ite_eq_left he]

/-- Four affine charts cover the lateral boundary up to area zero. -/
theorem wall_charts : WallCharts square perimeter 1 normal := by
  refine ⟨chart, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae edge_ae] with pz hp
  rcases side_normals hp with ⟨he,hn,_⟩ | ⟨he,hn,_⟩ | ⟨he,hn,_⟩ | ⟨he,hn,_⟩ <;>
    [use 0; use 1; use 2; use 3]
  all_goals
    exact ⟨by norm_num [chart, sideChart, mkVec3, he], zero_lt_one,
      by ext j; fin_cases j <;> simp [chart, sideChart, hn, horizVec3]⟩

theorem support : ∀ᵐ p ∂perimeter,
    dotProduct p (normal p) = 1 / 2 ∧ |dotProduct p (horizTangent (normal p))| ≤ 1 / 2 := by
  filter_upwards [edge_ae] with p hp
  rcases side_normals hp with ⟨he,hn,hq⟩ | ⟨he,hn,hq⟩ | ⟨he,hn,hq⟩ | ⟨he,hn,hq⟩ <;>
    norm_num [dotProduct, Fin.sum_univ_two, horizTangent, hn, he, hq]

/-- The translated cube normal agrees with the planar normal on each open wall. -/
private theorem side_normal {p : Vec2} (hp : Edge p) (z : ℝ) :
    cubeOutwardNormal (mkVec3 p z - offset) = horizVec3 (normal p) := by
  have h1 (x : ℝ) : x - -1 / 2 = 1 ↔ x = 1 / 2 := by constructor <;> intro <;> linarith
  have h0 (x : ℝ) : x - -1 / 2 = 0 ↔ x = -1 / 2 := sub_eq_zero
  simp only [cubeOutwardNormal, mkVec3, offset, horizVec3, offset₂, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h1, h0, normal]
  rcases hp with ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,hi⟩ | ⟨he,hi⟩
  · simp [he, eX]
  · ext i; fin_cases i <;> norm_num [he, eX]
  · simp only [ite_eq_right hi.2.ne, ite_eq_right hi.1.ne', ite_eq_left he]
    rfl
  · simp only [ite_eq_right hi.2.ne, ite_eq_right hi.1.ne',
      ite_eq_right (show p 1 ≠ 1 / 2 by linarith), ite_eq_left he]
    ext i; fin_cases i <;> simp [eY]

/-- On the walls the pressure is hydrostatic and both components of shear vanish. -/
theorem wall_loads (P w : ℝ) :
    ∀ᵐ pz ∂wallArea perimeter 1,
      wallPressure normal (traction P w) pz = P + w * pz.2 ∧
      wallShear normal (traction P w) pz = 0 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae edge_ae] with pz hp
  have he := side_normal hp pz.2
  simp only [wallPressure, wallShear, wallLateral, traction, he]
  rcases side_normals hp with ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ <;>
    simp [hn, horizVec3, horizTangent, horiz, pressure, dotProduct, Fin.sum_univ_two, mkVec3]

theorem wall_friction (hP : 0 ≤ P) (hw : 0 < w) {μw : ℝ} (hμ : 0 ≤ μw) :
    ∀ᵐ pz ∂wallArea perimeter 1,
      wallShear normal (traction P w) pz ≤ μw * wallPressure normal (traction P w) pz := by
  filter_upwards [wall_loads P w, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioo)] with pz hp hz
  rw [hp.1, hp.2]
  exact mul_nonneg hμ (add_nonneg hP (mul_nonneg hw.le hz.1.le))

/-! ## The corner condition and both load bounds -/

/-- The corner distance from the axis. At effective friction `1/3` this
also bounds the multiplier in the wall inequality. -/
def radius : ℝ := Real.sqrt (1 / 2)

theorem radius_pos : 0 < radius := Real.sqrt_pos.mpr (by norm_num)

theorem radius_sq : radius * radius = 1 / 2 := Real.mul_self_sqrt (by norm_num)

theorem radial_bound : ∀ p ∈ square, vec2Norm p ≤ radius := by
  intro p hp
  have hs (i : Fin 2) : p i * p i ≤ 1 / 4 := by
    have hi := hp i (mem_univ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.1.le) (sub_nonneg.mpr hi.2.le)]
  apply Real.sqrt_le_sqrt
  simp only [vec2NormSq, dotProduct, Fin.sum_univ_two]
  linarith [hs 0, hs 1]

theorem corner {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 3) :
    ∀ᵐ p ∂perimeter,
      let r := dotProduct p (normal p)
      let q := dotProduct p (horizTangent (normal p))
      μ * |q| < r ∧ μ / Real.sqrt (r ^ 2 - μ ^ 2 * q ^ 2) ≤ radius := by
  filter_upwards [support] with p hp
  dsimp only
  rw [hp.1]
  generalize dotProduct p (horizTangent (normal p)) = q at hp ⊢
  have hq : μ * |q| ≤ 1 / 6 := by
    nlinarith [mul_le_mul h1 hp.2 (abs_nonneg q) (by norm_num)]
  have hs : μ ^ 2 * q ^ 2 ≤ 1 / 36 := by
    have he := pow_le_pow_left₀ (mul_nonneg h0 (abs_nonneg q)) hq 2
    rw [mul_pow, sq_abs] at he
    linarith
  have hd : 0 < (1 / 2 : ℝ) ^ 2 - μ ^ 2 * q ^ 2 := by linarith
  refine ⟨by linarith, (div_le_iff₀ (Real.sqrt_pos.mpr hd)).mpr ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg radius_pos.le (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hd.le, sq radius, radius_sq]
  nlinarith [pow_le_pow_left₀ h0 h1 2]

/-- Application of the two-sided silo theorem with `L = R = √(1/2)`.
The effective wall coefficient need only be at most `1/3`. The rough floor
bounds hold for every nonnegative coefficient because the floor shear is zero. -/
theorem two_sided {ρ g μw : ℝ} (hP : 0 ≤ P) (hρ : 0 < ρ) (hg : 0 < g)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hsl : Real.tan φ < 2)
    (hμ : 0 ≤ μw) (he : min μw (Real.tan φ) ≤ 1 / 3) :
    let α := 2 * radius * K_plus φ (1 / 2)
    let lower := P * Real.exp (-α) + ρ * g * expQuot α 1
    let upper := P * Real.exp α + ρ * g * expQuotPos α 1
    let F := bottomForce square 1 (traction P (ρ * g))
    0 < α ∧ 0 < F ∧ lower ≤ F ∧ F ≤ upper ∧
    ∀ μb : ℝ, 0 ≤ μb →
      let eff := min μb (Real.tan φ)
      (1 / (1 + 1 / 2 * eff)) * lower ≤ F ∧ F ≤ (1 / (1 - 1 / 2 * eff)) * upper := by
  have hw := mul_pos hρ hg
  have ht := tan_pos_of_mem_Ioo hφ
  have hspec : radius * radius < 1 / Real.tan φ := by
    rw [radius_sq, lt_div_iff₀ ht]
    linarith
  obtain ⟨hQ,hF,hM,hB⟩ := loads P (ρ * g)
  have ha : volume.real square = 1 := by simp [Measure.real, area]
  have h := silo_two_sided (ρ := ρ) (g := g) (n := normal)
    (body P (ρ * g)) hφ zero_lt_one hw.le hμ (cone hφ hP hw) measurable_square
    (by simp [area]) radius_pos.le radial_bound (Or.inr ⟨rfl,wall_charts⟩)
    (wall_friction hP hw hμ) (corner (le_min hμ ht.le) he) radius_pos.le hspec hM
  have hK := K_plus_pos hφ (mul_nonneg radius_pos.le radius_pos.le) hspec
  rw [radius_sq] at hK
  simp only [radius_sq, hQ, hB, ha, mul_zero, sub_zero, add_zero, mul_one] at h
  exact ⟨mul_pos (mul_pos (by norm_num) radius_pos) hK,
    hF.symm ▸ add_pos_of_nonneg_of_pos hP hw, h.1, h.2.1,
    fun μb hb => h.2.2 μb hb (floor_friction hP hw hb)⟩

/-- A raw coefficient of two fails the strict corner test on a strip of
positive length. The effective coefficient in the example is essential. -/
theorem raw_corner_fails :
    ¬ (∀ᵐ p ∂perimeter, 2 * |dotProduct p (horizTangent (normal p))| < dotProduct p (normal p)) := by
  intro h
  simp only [perimeter, ae_add_measure_iff] at h
  have hx : Measurable (sideX 1) := by unfold sideX; fun_prop
  have hside := ae_of_ae_map hx.aemeasurable h.1.1.1
  have hsub : Ioo (3 / 4 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo (by norm_num) le_rfl
  have hpos : volume (Ioo (3 / 4 : ℝ) 1) ≠ 0 := by norm_num [Real.volume_Ioo]
  obtain ⟨t,ht,hlt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (hside.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have he : sideX 1 t 0 = 1 / 2 := by norm_num [sideX, offset₂]
  have hn : normal (sideX 1 t) = ![1, 0] := by rw [normal, ite_eq_left he]
  rw [hn] at hlt
  simp [dotProduct, Fin.sum_univ_two, horizTangent, he] at hlt
  change 2 * |-1 / 2 + t| < _ at hlt
  linarith [ht.1, le_abs_self (-1 / 2 + t)]

/-- Unit density, gravity and surcharge. The raw wall coefficient is two,
the transmitted coefficient is one third, and the floor carries two units. -/
theorem concrete :
    let φ := Real.arctan (1 / 3)
    let α := 2 * radius * K_plus φ (1 / 2)
    let t := traction 1 1
    Body (siloDomain square 1) (siloBoundaryMeasure square perimeter 1)
      (stress 1 1) (fun _ => eZ) t ∧
    (∀ x ∈ siloDomain square 1, InMohrCoulombZero φ (stress 1 1 x) ∧ stress 1 1 x ≠ 0) ∧
    WallCharts square perimeter 1 normal ∧
    (∀ᵐ pz ∂wallArea perimeter 1, wallShear normal t pz ≤ 2 * wallPressure normal t pz) ∧
    min 2 (Real.tan φ) = 1 / 3 ∧ topSurcharge square t = 1 ∧ bottomForce square 1 t = 2 ∧
    0 < α ∧ Real.exp (-α) + expQuot α 1 ≤ bottomForce square 1 t ∧
      bottomForce square 1 t ≤ Real.exp α + expQuotPos α 1 := by
  intro φ α t
  have hφ : 0 < φ ∧ φ < Real.pi / 2 :=
    ⟨Real.arctan_pos.mpr (by norm_num), Real.arctan_lt_pi_div_two _⟩
  have ht : Real.tan φ = 1 / 3 := Real.tan_arctan _
  have hm : min 2 (Real.tan φ) = 1 / 3 := by rw [ht]; norm_num
  have h := two_sided (P := 1) (ρ := 1) (g := 1) (μw := 2) zero_le_one zero_lt_one
    zero_lt_one hφ (by rw [ht]; norm_num) (by norm_num) hm.le
  simp only [one_mul] at h
  refine ⟨by simpa using body 1 1, fun _ hx => admissible hφ zero_le_one zero_lt_one hx,
    wall_charts, wall_friction zero_le_one zero_lt_one (by norm_num), hm,
    (loads 1 1).1, ?_, h.1, h.2.2.1, h.2.2.2.1⟩
  exact (loads 1 1).2.1.trans (by norm_num)

end GranularArching.ColumnExample
