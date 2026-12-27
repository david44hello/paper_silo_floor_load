-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Continuum
public import GranularArching.Theorems.SurfaceSplit

/-!
# Theorem 5A with a mixed weak normal on the chimney

Only the open lateral wall has an L¹ traction. Each horizontal face acts
linearly on C¹ vector lifts and sees just its own restriction. The scalar
Green pairing on the prism determines the sum of these three actions.
In particular the two shear moments are evaluations of functionals.

`WeakChimney.moment` retains the top moment. The specialization
`weak_chimney_mobilized` gives the stated ceiling and its load corollaries.
`WeakChimney.wall_compression` and `WeakChimney.floor_coulomb` derive the
respective boundary laws by testing the same mixed pairing.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Ambient lifts C¹ near the closed prism. -/
def chimneyLifts (B : Set Vec2) (H : ℝ) : Submodule ℝ (Vec3 → Vec3) where
  carrier := {v | ∀ x ∈ closure (siloDomain B H), ContDiffAt ℝ 1 v x}
  zero_mem' := fun _ _ => contDiffAt_const
  add_mem' := fun hv hw x hx => (hv x hx).add (hw x hx)
  smul_mem' := fun _ _ hv x hx => contDiffAt_const.smul (hv x hx)

/-- One face of the normal, with no density or pointwise values required. -/
structure ChimneyFace (B : Set Vec2) (H z : ℝ) where
  eval : chimneyLifts B H →ₗ[ℝ] ℝ
  congr : ∀ v w : chimneyLifts B H, (∀ p ∈ B, v.val (mkVec3 p z) = w.val (mkVec3 p z)) →
    eval v = eval w

variable {B : Set Vec2} {ν : Measure Vec2} {n : Vec2 → Vec2}
    {H z ρ g φ μ R U : ℝ} {σ : Vec3 → Mat3} {side : Vec3 → Vec3}

namespace ChimneyFace

def vertical (B : Set Vec2) (H : ℝ) : chimneyLifts B H :=
  ⟨fun _ => eZ, fun _ _ => contDiffAt_const⟩

def horizontal (B : Set Vec2) (H : ℝ) : chimneyLifts B H :=
  ⟨fun x => horizVec3 (horiz x), fun _ _ => contDiff_horizVec3.contDiffAt⟩

/-- Surcharge and top moment use the negative of the outward top action. -/
def Q (T : ChimneyFace B H 0) : ℝ := -T.eval (vertical B H)
def M0 (T : ChimneyFace B H 0) : ℝ := -T.eval (horizontal B H)

/-- Trapdoor load and signed shear moment use the outward bottom action. -/
def F (T : ChimneyFace B H H) : ℝ := T.eval (vertical B H)
def M (T : ChimneyFace B H H) : ℝ := T.eval (horizontal B H)

theorem scale_on_face (T : ChimneyFace B H z) (v w : chimneyLifts B H) (a : ℝ)
    (he : ∀ p ∈ B, v.val (mkVec3 p z) = a • w.val (mkVec3 p z)) :
    T.eval v = a * T.eval w := by
  rw [T.congr v (a • w) he, map_smul, smul_eq_mul]

/-- The floor Coulomb law in dual form. A smooth test field in the dual
cone on the bottom face has nonnegative pairing with the bottom normal. -/
def Coulomb (T : ChimneyFace B H H) (μb : ℝ) : Prop :=
  ∀ v : chimneyLifts B H, ContDiff ℝ 1 v.val →
    (∀ p ∈ B, μb * vec2Norm (horiz (v.val (mkVec3 p H))) ≤ v.val (mkVec3 p H) 2) →
    0 ≤ T.eval v

theorem Coulomb.load {T : ChimneyFace B H H} {μb : ℝ} (h : T.Coulomb μb) : 0 ≤ T.F := by
  refine h (vertical B H) contDiff_const ?_
  intro p _
  simp [vertical, eZ, horiz, vec2Norm, vec2NormSq, dotProduct, Fin.sum_univ_two]

/-- Testing the two signs of the horizontal displacement controls the
moment without taking absolute values of a traction density. -/
theorem Coulomb.moment {T : ChimneyFace B H H} {μb : ℝ} (h : T.Coulomb μb)
    (hμb : 0 ≤ μb) (hdom : ∀ p ∈ B, vec2Norm p ≤ R) : |T.M| ≤ μb * R * T.F := by
  have hv : ContDiff ℝ 1 (vertical B H).val := contDiff_const
  have hu : ContDiff ℝ 1 (horizontal B H).val := contDiff_horizVec3
  have h₁ : 0 ≤ T.eval ((μb * R) • vertical B H + horizontal B H) := by
    refine h _ ((contDiff_const.smul hv).add hu) ?_
    intro p hp
    simpa [vertical, horizontal, mkVec3, horiz, horizVec3, eZ, vec2Norm,
      vec2NormSq, dotProduct, Fin.sum_univ_two] using mul_le_mul_of_nonneg_left (hdom p hp) hμb
  have h₂ : 0 ≤ T.eval ((μb * R) • vertical B H - horizontal B H) := by
    refine h _ ((contDiff_const.smul hv).sub hu) ?_
    intro p hp
    simpa [vertical, horizontal, mkVec3, horiz, horizVec3, eZ, vec2Norm,
      vec2NormSq, dotProduct, Fin.sum_univ_two] using mul_le_mul_of_nonneg_left (hdom p hp) hμb
  rw [map_add, map_smul, smul_eq_mul] at h₁
  rw [map_sub, map_smul, smul_eq_mul] at h₂
  unfold M F
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

end ChimneyFace

/-- The side field is used only up to equality a.e. for `siloWallMeasure ν H`,
the pushforward of perimeter times depth on the open wall. The pairing is
for every lift and contains no load or moment estimates. For the constant
body force in the theorem, componentwise L¹ stress suffices. -/
structure WeakChimney (B : Set Vec2) (ν : Measure Vec2) (H : ℝ)
    (σ : Vec3 → Mat3) (b side : Vec3 → Vec3)
    (top : ChimneyFace B H 0) (bot : ChimneyFace B H H) : Prop where
  stress : ∀ i j, IntegrableOn (fun x => σ x i j) (siloDomain B H) volume
  traction : ∀ i, Integrable (fun x => side x i) (siloWallMeasure ν H)
  pairing : ∀ v : chimneyLifts B H,
    (∫ x in siloDomain B H, dotProduct (v.val x) (b x)) +
      (∫ x in siloDomain B H, frobInner (gradVec v.val x) (σ x)) =
    top.eval v + bot.eval v + ∫ x, dotProduct (v.val x) (side x) ∂siloWallMeasure ν H

namespace WeakChimney

variable {top : ChimneyFace B H 0} {bot : ChimneyFace B H H}
    {b : Vec3 → Vec3}

private lemma prism_open (hB : IsOpen B) (H : ℝ) : IsOpen (siloDomain B H) :=
  (hB.preimage (show Continuous horiz by unfold horiz; fun_prop)).inter
    (isOpen_Ioo.preimage (continuous_apply 2))

private lemma base_bounded (hdom : ∀ p ∈ B, vec2Norm p ≤ R) : Bornology.IsBounded B := by
  apply (isCompact_Icc (a := (![-R, -R] : Vec2)) (b := ![R, R])).isBounded.subset
  intro p hp
  have hcoord (i : Fin 2) : |p i| ≤ R := by
    refine le_trans ?_ (hdom p hp)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    fin_cases i <;> simp [vec2NormSq, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  constructor
  · intro i
    fin_cases i
    · exact (abs_le.mp (hcoord 0)).1
    · exact (abs_le.mp (hcoord 1)).1
  · intro i
    fin_cases i
    · exact (abs_le.mp (hcoord 0)).2
    · exact (abs_le.mp (hcoord 1)).2

private lemma prism_compact (hb : Bornology.IsBounded B) (H : ℝ) :
    IsCompact (closure (siloDomain B H)) := by
  have hc := hb.isCompact_closure.prod (isCompact_Icc (a := 0) (b := H))
  have hm : Continuous (fun pz : Vec2 × ℝ => mkVec3 pz.1 pz.2) := by
    unfold mkVec3
    fun_prop
  apply Bornology.IsBounded.isCompact_closure
  apply (hc.image hm).isBounded.subset
  intro x hx
  refine ⟨(horiz x, x 2), ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

private lemma wall_mem (hB : IsOpen B) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H) :
    ∀ᵐ x ∂siloWallMeasure ν H, x ∈ closure (siloDomain B H) := by
  rw [← hw]
  filter_upwards [ae_restrict_mem (measurableSet_siloWall B H)] with x hx
  apply frontier_subset_closure
  rw [frontier_siloDomain hB hH]
  exact Or.inr hx

private lemma tests (h : WeakChimney B ν H σ b side top bot)
    (hB : IsOpen B) (hb : Bornology.IsBounded B) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    {v : Vec3 → Vec3} (hv : ContDiff ℝ 1 v) :
    IntegrableOn (fun x => frobInner (gradVec v x) (σ x)) (siloDomain B H) volume ∧
    Integrable (fun x => dotProduct (v x) (side x)) (siloWallMeasure ν H) := by
  have hc := prism_compact hb H
  have hi : ∀ᵐ x ∂volume.restrict (siloDomain B H), x ∈ closure (siloDomain B H) :=
    ae_restrict_of_forall_mem (prism_open hB H).measurableSet (fun _ hx => subset_closure hx)
  have hv' (i : Fin 3) : ContDiff ℝ 1 (fun x => v x i) := by fun_prop
  constructor
  · exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      integrable_of_compact_weight hc hi (((hv' i).continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := (Pi.single j 1 : Vec3)))) (h.stress i j)
  · exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_of_compact_weight hc (wall_mem hB hH hw) (hv' i).continuous (h.traction i)

/-! ## The wall comparison and the bulk virial inequality -/

private lemma wall_decomp (p u v : Vec2) (hu : vec2NormSq u = 1) :
    dotProduct p v = dotProduct p u * dotProduct u v +
      dotProduct p (horizTangent u) * dotProduct (horizTangent u) v := by
  have he : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simpa [vec2NormSq, dotProduct, Fin.sum_univ_two, sq] using hu
  simp only [dotProduct, horizTangent, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(p 0 * v 0 + p 1 * v 1) * he

private lemma wall_comparison (hμ : 0 < μ) (hU : 0 < U)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hp : ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n side pz)
    (hm : ∀ᵐ pz ∂wallArea ν H, side (mkVec3 pz.1 pz.2) 2 = μ * wallPressure n side pz)
    (hl : ∀ᵐ pz ∂wallArea ν H, wallLateral n side pz = 0) :
    ∀ᵐ pz ∂wallArea ν H,
      μ / U * dotProduct pz.1 (horiz (side (mkVec3 pz.1 pz.2))) ≤ side (mkVec3 pz.1 pz.2) 2 := by
  have hs : ∀ᵐ pz ∂wallArea ν H, dotProduct pz.1 (n pz.1) ≤ U :=
    Measure.quasiMeasurePreserving_fst.ae hu
  filter_upwards [hp, hm, hl, hs] with pz ⟨hn, hnn⟩ hm' hl' hs'
  unfold wallLateral at hl'
  rw [wall_decomp _ _ _ hn, hl', mul_zero, add_zero, ← mul_assoc, hm']
  apply mul_le_mul_of_nonneg_right _ hnn
  rw [div_mul_eq_mul_div, div_le_iff₀ hU]
  exact mul_le_mul_of_nonneg_left hs' hμ.le

private lemma wall_integral {L a : ℝ}
    (hs : ∀ᵐ pz ∂wallArea ν H,
      L * dotProduct pz.1 (horiz (side (mkVec3 pz.1 pz.2))) ≤ side (mkVec3 pz.1 pz.2) 2)
    (hi : Integrable (fun x => dotProduct ((L * Real.exp (a * x 2)) • horizVec3 (horiz x))
      (side x)) (siloWallMeasure ν H))
    (hj : Integrable (fun x => dotProduct (Real.exp (a * x 2) • eZ) (side x))
      (siloWallMeasure ν H)) :
    (∫ x, dotProduct ((L * Real.exp (a * x 2)) • horizVec3 (horiz x)) (side x)
      ∂siloWallMeasure ν H) ≤
    ∫ x, dotProduct (Real.exp (a * x 2) • eZ) (side x) ∂siloWallMeasure ν H := by
  have he := measurable_mkVec3_prod.aemeasurable (μ := wallArea ν H)
  rw [siloWallMeasure, integral_map he hi.aestronglyMeasurable,
    integral_map he hj.aestronglyMeasurable]
  refine integral_mono_ae ((integrable_map_measure hi.aestronglyMeasurable he).mp hi)
    ((integrable_map_measure hj.aestronglyMeasurable he).mp hj) ?_
  filter_upwards [hs] with pz hp
  have hh := mul_le_mul_of_nonneg_left hp (Real.exp_pos (a * pz.2)).le
  simp [mkVec3, eZ, horiz, horizVec3, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] at hh ⊢
  linarith only [hh]

private lemma bulk_virial {L : ℝ} {A : Mat3} {x : Vec3}
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hL : 0 < L)
    (hx : vec2Norm (horiz x) ≤ R) (hA : InMohrCoulombZero φ A) :
    let a := 2 * L * K_minus φ (L * R)
    frobInner (gradVec (fun y => Real.exp (a * y 2) • eZ) x) A ≤
    frobInner (gradVec (fun y => (L * Real.exp (a * y 2)) • horizVec3 (horiz y)) x) A := by
  intro a
  let K := K_minus φ (L * R)
  have hK : 0 < K := K_minus_pos hφ
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans hx
  have hc := (lemma_3_lower hφ (mul_nonneg hL.le hR) hK).mpr le_rfl
  have hv := horiz_virial_ge_zero hφ hc hA
    (show |L * K| * vec2Norm (horiz x) ≤ L * R * K by
      rw [abs_of_pos (mul_pos hL hK), mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hL.le) hK.le)
  rw [frobInner_gradVec_exp_horiz, frobInner_gradVec_exp_eZ]
  have hp := mul_nonneg (mul_pos hL (Real.exp_pos (a * x 2))).le hv
  dsimp [a, K] at hp ⊢
  linarith only [hp]

/-! ## Evaluation of the two exponential tests -/

private lemma comparison (h : WeakChimney B ν H σ (fun _ => (ρ * g) • eZ) side top bot)
    {L : ℝ} (hL : 0 < L) (hB : IsOpen B) (hH : 0 < H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hdom : ∀ p ∈ B, vec2Norm p ≤ R)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hy : YieldField (siloDomain B H) σ φ 0)
    (hs : ∀ᵐ pz ∂wallArea ν H,
      L * dotProduct pz.1 (horiz (side (mkVec3 pz.1 pz.2))) ≤ side (mkVec3 pz.1 pz.2) 2) :
    let a := 2 * L * K_minus φ (L * R)
    Real.exp (a * H) * (bot.F - L * bot.M) ≤
      top.Q - L * top.M0 + ρ * g * volume.real B * expQuotPos a H := by
  intro a
  have hb := base_bounded hdom
  have hfin : volume B ≠ ⊤ := (measure_lt_top_mono subset_closure
    hb.isCompact_closure.measure_lt_top).ne
  have hv := contDiffOn_univ.mp (contDiffOn_exp_eZ a univ)
  have hu := contDiffOn_univ.mp (contDiffOn_exp_horiz L a univ)
  let v : chimneyLifts B H := ⟨_, fun _ _ => hv.contDiffAt⟩
  let u : chimneyLifts B H := ⟨_, fun _ _ => hu.contDiffAt⟩
  have hZ := h.pairing v
  have hP := h.pairing u
  rw [top.scale_on_face v (ChimneyFace.vertical B H) 1
      (by intro p _; simp [v, ChimneyFace.vertical, mkVec3]),
    bot.scale_on_face v (ChimneyFace.vertical B H) (Real.exp (a * H)) (fun _ _ => rfl),
    one_mul] at hZ
  rw [top.scale_on_face u (ChimneyFace.horizontal B H) L
      (by intro p _; simp [u, ChimneyFace.horizontal, mkVec3]),
    bot.scale_on_face u (ChimneyFace.horizontal B H) (L * Real.exp (a * H))
      (fun _ _ => rfl)] at hP
  have hbody : (∫ x in siloDomain B H, dotProduct (v.val x) ((ρ * g) • eZ)) =
      ρ * g * volume.real B * expQuotPos a H := by
    have he : (fun x => dotProduct (v.val x) ((ρ * g) • eZ)) =
        fun x => (ρ * g) * Real.exp (a * x 2) := by
      ext x
      simp [v, eZ, dotProduct, Fin.sum_univ_three]
      ring
    rw [he, integral_const_mul, integral_siloDomain_exp hH.le hB.measurableSet hfin a, mul_assoc]
    ring
  have hzero : (fun x => dotProduct (u.val x) ((ρ * g) • eZ)) = fun _ => 0 := by
    ext x
    simp [u, eZ, horizVec3, dotProduct, Fin.sum_univ_three]
  rw [hbody] at hZ
  rw [hzero, integral_zero, zero_add] at hP
  obtain ⟨iv,jv⟩ := h.tests hB hb hH hw hv
  obtain ⟨iu,ju⟩ := h.tests hB hb hH hw hu
  have hwall := wall_integral hs ju jv
  have hvol : (∫ x in siloDomain B H, frobInner (gradVec v.val x) (σ x)) ≤
      ∫ x in siloDomain B H, frobInner (gradVec u.val x) (σ x) := by
    refine integral_mono_ae iv iu ?_
    filter_upwards [hy.zero, ae_restrict_mem (prism_open hB H).measurableSet] with x hx hx'
    exact bulk_virial hφ hL (hdom _ hx'.1) hx
  unfold ChimneyFace.F ChimneyFace.M ChimneyFace.M0 ChimneyFace.Q
  dsimp only [u, v] at hvol hZ hP
  linarith only [hZ, hP, hwall, hvol]

/-! ## Transmission with two unrepresented faces

Use `exp(k s)` on a supporting level set, as in the proof of
`trace_level_integral`. The wall has a dominated limit. The two remaining
terms are kept as scalar actions, with their limits computed by restriction.
-/

private lemma level_limit {m : Measure Vec3} {s f : Vec3 → ℝ}
    (hs : Continuous s) (hs' : ∀ᵐ x ∂m, s x ≤ 0) (hf : Integrable f m) :
    Tendsto (fun k : ℕ => ∫ x, Real.exp (k * s x) * f x ∂m) atTop
      (𝓝 (∫ x in {x | s x = 0}, f x ∂m)) := by
  rw [← integral_indicator (isClosed_eq hs continuous_const).measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun k => (show Continuous (fun x => Real.exp (k * s x)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hf.norm ?_ ?_
  · intro k
    filter_upwards [hs'] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx))
  · filter_upwards [hs'] with x hx
    by_cases h : s x = 0
    · simp [h]
    · rw [indicator_of_notMem (show x ∉ {x | s x = 0} from h)]
      simp_rw [Real.exp_natCast_mul]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (s x)).le
        (Real.exp_lt_one_iff.mpr (lt_of_le_of_ne hx h))).mul_const (f x)

private lemma level_gradient {s : Vec3 → ℝ} {v : Vec3 → Vec3} (k : ℕ)
    (hs : ContDiff ℝ 1 s) (hv : ContDiff ℝ 1 v) (x : Vec3) (A : Mat3) :
    frobInner (gradVec (fun y => Real.exp (k * s y) • v y) x) A =
      Real.exp (k * s x) * frobInner (gradVec v x) A +
      Real.exp (k * s x) * k * dotProduct (v x) (A.mulVec (levelGrad s x)) := by
  have hcoord (i j : Fin 3) :
      gradVec (fun y => Real.exp (k * s y) • v y) x i j =
        Real.exp (k * s x) * gradVec v x i j +
        Real.exp (k * s x) * k * v x i * levelGrad s x j := by
    have hvi : ContDiff ℝ 1 (fun y => v y i) := by fun_prop
    have h1 := ((hs.differentiable one_ne_zero x).hasFDerivAt.const_mul (k : ℝ)).exp
    have h2 := h1.mul (hvi.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ ((fun y => Real.exp (k * s y)) * (fun y => v y i)) x (Pi.single j 1) = _
    rw [h2.fderiv]
    change Real.exp (k * s x) * gradVec v x i j +
      v x i * (Real.exp (k * s x) * (k * levelGrad s x j)) = _
    ring
  simp only [frobInner, hcoord, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {b₀ : Vec3} {v : Vec3 → Vec3} {s : Vec3 → ℝ}

private def weightedLift (B : Set Vec2) (H : ℝ) (hs : ContDiff ℝ 1 s)
    (hv : ContDiff ℝ 1 v) (k : ℕ) : chimneyLifts B H :=
  ⟨fun x => Real.exp (k * s x) • v x, fun _ _ =>
    ((Real.contDiff_exp.comp (contDiff_const.mul hs)).smul hv).contDiffAt⟩

private theorem level_nonneg (h : WeakChimney B ν H σ (fun _ => b₀) side top bot)
    (hB : IsOpen B) (hb : Bornology.IsBounded B) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hs : ContDiff ℝ 1 s) (hi : ∀ᵐ x ∂volume.restrict (siloDomain B H), s x < 0)
    (ho : ∀ᵐ x ∂siloWallMeasure ν H, s x ≤ 0) (hv : ContDiff ℝ 1 v)
    (hf : ∀ᵐ x ∂volume.restrict (siloDomain B H),
      0 ≤ dotProduct (v x) ((σ x).mulVec (levelGrad s x)))
    {q : ℝ} (hq : Tendsto (fun k => top.eval (weightedLift B H hs hv k) +
      bot.eval (weightedLift B H hs hv k)) atTop (𝓝 q)) :
    0 ≤ q + ∫ x in {x | s x = 0}, dotProduct (v x) (side x) ∂siloWallMeasure ν H := by
  obtain ⟨hg, ht⟩ := h.tests hB hb hH hw hv
  have hd : IntegrableOn (fun x => dotProduct (v x) b₀) (siloDomain B H) volume := by
    have hc : Continuous (fun x => dotProduct (v x) b₀) := by
      have := hv.continuous
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    exact (hc.continuousOn.integrableOn_compact (prism_compact hb H)).mono_set subset_closure
  have hi' := hi.mono fun _ hx => hx.le
  have hlim := (level_limit hs.continuous hi' hd).add (level_limit hs.continuous hi' hg)
  have hzero : (volume.restrict (siloDomain B H)) {x | s x = 0} = 0 :=
    measure_mono_null (fun _ hx => not_lt.mpr (le_of_eq (Eq.symm hx))) (ae_iff.mp hi)
  simp only [setIntegral_measure_zero _ hzero, add_zero] at hlim
  apply le_of_tendsto_of_tendsto hlim (hq.add (level_limit hs.continuous ho ht))
  filter_upwards with k
  have hpair := h.pairing (weightedLift B H hs hv k)
  simp only [weightedLift, smul_dotProduct, smul_eq_mul] at hpair
  refine le_trans ?_ hpair.le
  apply add_le_add le_rfl
  have hweight : IntegrableOn (fun x => Real.exp (k * s x) * frobInner (gradVec v x) (σ x))
      (siloDomain B H) volume :=
    integrable_of_compact_weight (prism_compact hb H)
      (ae_restrict_of_forall_mem (prism_open hB H).measurableSet (fun _ hx => subset_closure hx))
      (by fun_prop) hg
  have hd' : ContDiff ℝ 1 (fun x => Real.exp (k * s x) • v x) := by fun_prop
  apply integral_mono_ae hweight (h.tests hB hb hH hw hd').1
  filter_upwards [hf] with x hx
  rw [level_gradient k hs hv]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hx)

private theorem chart_pressure [IsFiniteMeasure (siloWallMeasure ν H)]
    (h : WeakChimney B ν H σ (fun _ => b₀) side top bot)
    (hB : IsOpen B) (hb : Bornology.IsBounded B) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hy : YieldField (siloDomain B H) σ φ 0)
    (C : SupportingChart (siloDomain B H) (siloBoundaryMeasure B ν H)) :
    ∀ᵐ x ∂siloWallMeasure ν H, C.s x = 0 → 0 < C.w x → 0 ≤ dotProduct (C.n x) (side x) := by
  let r := fun x : Vec3 => x 2 * (H - x 2)
  let u := fun x => (r x * C.w x) • C.n x
  have hr : ContDiff ℝ 1 r := by unfold r; fun_prop
  have hu : ContDiff ℝ 1 u := (hr.mul C.hw).smul C.hn
  have hsign : ∀ᵐ x ∂siloWallMeasure ν H, C.s x = 0 → 0 ≤ dotProduct (u x) (side x) := by
    refine (ae_restrict_iff' (isClosed_eq C.hs.continuous continuous_const).measurableSet).mp ?_
    apply trace_ae_nonneg (h.tests hB hb hH hw hu).2.integrableOn
    intro ψ hψ hp
    let v := fun x => ψ x • u x
    have hv : ContDiff ℝ 1 v := hψ.smul hu
    have hf : ∀ᵐ x ∂volume.restrict (siloDomain B H),
        0 ≤ dotProduct (v x) ((σ x).mulVec (levelGrad C.s x)) := by
      filter_upwards [hy.zero, C.gradient, ae_restrict_mem (prism_open hB H).measurableSet]
        with x hx hg hx'
      by_cases hz : C.w x = 0
      · simp [v, u, hz]
      have hc := (C.hw0 x).lt_of_ne (Ne.symm hz)
      obtain ⟨a, ha, he⟩ := hg hc
      have hn := ((lemma_1_mc_equiv_zero hφ hx.1).mp hx (C.n x) (C.unit x hc)).1
      have hr' : 0 < r x := mul_pos hx'.2.1 (sub_pos.mpr hx'.2.2)
      dsimp only [v, u]
      rw [he, Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
      exact mul_nonneg (hp x) (mul_nonneg (mul_pos hr' hc).le (mul_nonneg ha hn))
    have hz (k : ℕ) : top.eval (weightedLift B H C.hs hv k) +
        bot.eval (weightedLift B H C.hs hv k) = 0 := by
      rw [top.congr _ 0 (by intro p _; simp [weightedLift, v, u, r, mkVec3]),
        bot.congr _ 0 (by intro p _; simp [weightedLift, v, u, r, mkVec3]), map_zero, map_zero,
        zero_add]
    have hlim := h.level_nonneg hB hb hH hw C.hs C.inside
      (ae_add_measure_iff.mp C.outside).2 hv hf (q := 0) (by simp_rw [hz]; exact tendsto_const_nhds)
    simpa only [zero_add, v, smul_dotProduct, smul_eq_mul] using hlim
  have hs : ∀ᵐ x ∂siloWallMeasure ν H, x ∈ siloWall B H := by
    rw [← hw]
    exact ae_restrict_mem (measurableSet_siloWall B H)
  filter_upwards [hs, hsign] with x hx hx'
  intro he hc
  have hp := hx' he
  dsimp only [u] at hp
  rw [smul_dotProduct, smul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (mul_pos (mul_pos hx.1.1 (sub_pos.mpr hx.1.2)) hc)

/-- Compression on smooth pieces follows from the bulk yield cone. The
cutoff `z (H - z)` makes both horizontal actions exactly zero, even for
faces with no density. -/
theorem wall_compression [IsFiniteMeasure (siloWallMeasure ν H)]
    (h : WeakChimney B ν H σ (fun _ => b₀) side top bot)
    (hB : IsOpen B) (hb : Bornology.IsBounded B) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hy : YieldField (siloDomain B H) σ φ 0)
    (hd : PlanarDefiningFunctions B ν n) :
    ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n side pz := by
  obtain ⟨C, hc⟩ := WallCharts.of_planar hd H
  have ha : ∀ᵐ x ∂siloWallMeasure ν H, ∀ i, (C i).s x = 0 → 0 < (C i).w x →
      0 ≤ dotProduct ((C i).n x) (side x) :=
    ae_all_iff.mpr fun i => h.chart_pressure hB hb hH hw hφ hy (C i)
  have hm := ae_of_ae_map (μ := wallArea ν H) measurable_mkVec3_prod.aemeasurable ha
  filter_upwards [hm, hc] with pz hp hc'
  obtain ⟨i, hs, hw', hn⟩ := hc'
  have hu := (C i).unit _ hw'
  have he := hp i hs hw'
  rw [hn] at hu he
  constructor
  · simpa [vec2NormSq, vec3NormSq, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      horizVec3] using hu
  · simpa [wallPressure, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      horizVec3, horiz] using he

/-- Testing the flux on translated identity fields gives integrable normal
components. With unit normals this gives finite perimeter, so no separate
wall finiteness assumption is needed for transmission in the ceiling. -/
private lemma finite_wall (hpos : 0 < volume.real B) (hflux : PlanarFlux B ν n)
    (hd : PlanarDefiningFunctions B ν n) (hH : 0 < H) :
    IsFiniteMeasure (siloWallMeasure ν H) := by
  have hunit : ∀ᵐ p ∂ν, vec2NormSq (n p) = 1 := by
    obtain ⟨C, hc⟩ := WallCharts.of_planar hd H
    have : (ae (volume.restrict (Ioo 0 H))).NeBot :=
      ae_restrict_neBot.mpr (by rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hH).ne')
    filter_upwards [Measure.ae_ae_of_ae_prod hc] with p hp
    obtain ⟨z, i, _, hw, hn⟩ := hp.exists
    have hu := (C i).unit _ hw
    rw [hn] at hu
    simpa [vec2NormSq, vec3NormSq, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      horizVec3] using hu
  have hi (u : Vec2) : Integrable (fun p => dotProduct (p + u) (n p)) ν := by
    have he := hflux (fun x => x + u) (contDiff_id.add contDiff_const)
    have hdv (x : Vec2) :
        (∑ i : Fin 2, fderiv ℝ (fun y : Vec2 => (y + u) i) x (Pi.single i 1)) = 2 := by
      simp only [Pi.add_apply, Fin.sum_univ_two,
        ((hasFDerivAt_apply (𝕜 := ℝ) _ x).add_const _).fderiv]
      norm_num
    simp_rw [hdv] at he
    rw [setIntegral_const, smul_eq_mul] at he
    by_contra h
    rw [integral_undef h] at he
    linarith
  have hcomp (i : Fin 2) : Integrable (fun p => n p i) ν := by
    refine ((hi (Pi.single i 1)).sub (hi 0)).congr ?_
    filter_upwards with p
    simp [add_dotProduct]
  have hone : Integrable (fun _ => (1 : ℝ)) ν := by
    refine ((hcomp 0).abs.add (hcomp 1).abs).mono' aestronglyMeasurable_const ?_
    filter_upwards [hunit] with p hp
    simp only [Real.norm_eq_abs, abs_one, Pi.add_apply]
    simp only [vec2NormSq, dotProduct, Fin.sum_univ_two] at hp
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (n p 0), sq_abs (n p 1),
      mul_nonneg (abs_nonneg (n p 0)) (abs_nonneg (n p 1))]
  let _ : IsFiniteMeasure ν := (integrable_const_iff.mp hone).resolve_left one_ne_zero
  unfold siloWallMeasure
  infer_instance

/-- The signed comparison also works with a nonzero top moment. The
support may change sign. Only its a.e. upper bound enters the rate. -/
theorem moment (h : WeakChimney B ν H σ (fun _ => (ρ * g) • eZ) side top bot)
    (hB : IsOpen B) (hne : B.Nonempty) (hH : 0 < H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 < μ)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hdom : ∀ p ∈ B, vec2Norm p ≤ R) (hflux : PlanarFlux B ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (hy : YieldField (siloDomain B H) σ φ 0)
    (hp : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
      0 ≤ wallPressure n side pz) ∨ PlanarDefiningFunctions B ν n)
    (hm : ∀ᵐ pz ∂wallArea ν H, side (mkVec3 pz.1 pz.2) 2 = μ * wallPressure n side pz)
    (hl : ∀ᵐ pz ∂wallArea ν H, wallLateral n side pz = 0) :
    let L := μ / U
    let β := 2 * L * K_minus φ (L * R)
    0 < U ∧ 0 < L ∧ 0 < β ∧ bot.F - L * bot.M ≤
      (top.Q - L * top.M0) * Real.exp (-β * H) +
        ρ * g * volume.real B * ((1 - Real.exp (-β * H)) / β) := by
  intro L β
  have hb := base_bounded hdom
  have hpos : 0 < volume.real B := ENNReal.toReal_pos (hB.measure_ne_zero volume hne)
    (measure_lt_top_mono subset_closure hb.isCompact_closure.measure_lt_top).ne
  have hU := support_bound_pos hpos hflux hu
  have hL : 0 < L := div_pos hμ hU
  have hβ : 0 < β := mul_pos (mul_pos two_pos hL) (K_minus_pos hφ)
  have hc : ∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧ 0 ≤ wallPressure n side pz := by
    rcases hp with hp | hd
    · exact hp
    · let _ := finite_wall hpos hflux hd hH
      exact h.wall_compression hB hb hH hw hφ hy hd
  have hcmp := h.comparison hL hB hH hφ hdom hw hy (wall_comparison hμ hU hu hc hm hl)
  have he : Real.exp (β * H) * Real.exp (-β * H) = 1 := by
    rw [← Real.exp_add, show β * H + -β * H = 0 by ring, Real.exp_zero]
  have hq : expQuotPos β H * Real.exp (-β * H) = (1 - Real.exp (-β * H)) / β := by
    rw [expQuotPos, ite_eq_right hβ.ne', div_mul_eq_mul_div, sub_mul, he, one_mul]
  refine ⟨hU, hL, hβ, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hcmp (Real.exp_pos (-β * H)).le
  rw [mul_right_comm, he, one_mul, add_mul, mul_assoc (ρ * g * volume.real B), hq] at hmul
  exact hmul

/-! ## The friction cap on the weak bottom face -/

private lemma dual_vertical {u t : Vec3} (ht : ConeTrace φ eZ t)
    (hu : Real.tan φ * vec2Norm (horiz u) ≤ u 2) : 0 ≤ dotProduct u t := by
  have hv : 0 ≤ t 2 ∧ vec2Norm (horiz t) ≤ t 2 * Real.tan φ := by
    simpa [ConeTrace, vec3Norm, vec3NormSq, vec2Norm, vec2NormSq, eZ, horiz,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using ht
  have hcs (a b : Vec2) : |dotProduct a b| ≤ vec2Norm a * vec2Norm b := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs, mul_pow, Real.sq_sqrt (vec2NormSq_nonneg a),
      Real.sq_sqrt (vec2NormSq_nonneg b)]
    simp only [vec2NormSq, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]
  have hh : -dotProduct (horiz u) (horiz t) ≤ u 2 * t 2 := by
    calc
      _ ≤ |dotProduct (horiz u) (horiz t)| := neg_le_abs _
      _ ≤ vec2Norm (horiz u) * vec2Norm (horiz t) := hcs _ _
      _ ≤ vec2Norm (horiz u) * (t 2 * Real.tan φ) :=
        mul_le_mul_of_nonneg_left hv.2 (Real.sqrt_nonneg _)
      _ = Real.tan φ * vec2Norm (horiz u) * t 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hv.1
  simp [dotProduct, horiz, Fin.sum_univ_two, Fin.sum_univ_three] at hh ⊢
  linarith only [hh]

/-- The bulk law transmits to the bottom functional. Extend a test
constantly in depth and multiply by exp(k(z-H)). The top contribution
decays and the open wall gives zero in the limit. -/
theorem floor_coulomb (h : WeakChimney B ν H σ (fun _ => b₀) side top bot)
    (hB : IsOpen B) (hb : Bornology.IsBounded B) (hH : 0 < H)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hy : YieldField (siloDomain B H) σ φ 0) :
    bot.Coulomb (Real.tan φ) := by
  intro u hu hcone
  let s := fun x : Vec3 => x 2 - H
  let v := fun x : Vec3 => u.val (mkVec3 (horiz x) H)
  have hv : ContDiff ℝ 1 v := by
    refine hu.comp (g := u.val) (f := fun x : Vec3 => mkVec3 (horiz x) H) ?_
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_coord 0
    · exact contDiff_coord 1
    · exact contDiff_const
  have hs : ContDiff ℝ 1 s := (contDiff_coord 2).sub contDiff_const
  have hi : ∀ᵐ x ∂volume.restrict (siloDomain B H), s x < 0 :=
    ae_restrict_of_forall_mem (prism_open hB H).measurableSet fun _ hx => sub_neg.mpr hx.2.2
  have ho : ∀ᵐ x ∂siloWallMeasure ν H, s x < 0 := by
    rw [← hw]
    exact ae_restrict_of_forall_mem (measurableSet_siloWall B H) fun _ hx => sub_neg.mpr hx.1.2
  have hf : ∀ᵐ x ∂volume.restrict (siloDomain B H),
      0 ≤ dotProduct (v x) ((σ x).mulVec (levelGrad s x)) := by
    filter_upwards [hy.zero, ae_restrict_mem (prism_open hB H).measurableSet] with x hx hx'
    have he : levelGrad s x = eZ := by
      ext j
      unfold levelGrad s
      rw [((hasFDerivAt_coord 2 x).sub_const H).fderiv]
      change (Pi.single j 1 : Vec3) (2 : Fin 3) = eZ j
      fin_cases j <;> simp [eZ]
    rw [he]
    have ht : ConeTrace φ eZ ((σ x).mulVec eZ) :=
      (lemma_1_mc_equiv_zero hφ hx.1).mp hx eZ
        (by simp [eZ, vec3NormSq, dotProduct, Fin.sum_univ_three])
    exact dual_vertical ht (hcone _ hx'.1)
  let w : chimneyLifts B H := ⟨v, fun _ _ => hv.contDiffAt⟩
  have hq : Tendsto (fun k => top.eval (weightedLift B H hs hv k) +
      bot.eval (weightedLift B H hs hv k)) atTop (𝓝 (bot.eval u)) := by
    have hz (k : ℕ) : top.eval (weightedLift B H hs hv k) =
        Real.exp (-H) ^ k * top.eval w := by
      rw [← Real.exp_natCast_mul]
      apply top.scale_on_face
      intro p _
      simp [weightedLift, s, mkVec3, w]
    have he (k : ℕ) : bot.eval (weightedLift B H hs hv k) = bot.eval u := by
      apply bot.congr
      intro p _
      have hp : horiz (mkVec3 p H) = p := by ext i; fin_cases i <;> rfl
      change Real.exp ((k : ℝ) * (H - H)) • u.val (mkVec3 (horiz (mkVec3 p H)) H) = _
      simp [hp]
    simp_rw [hz, he]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-H)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hH))).mul_const (top.eval w)).add_const (bot.eval u)
  have ht := h.level_nonneg hB hb hH hw hs hi (ho.mono fun _ hx => hx.le) hv hf hq
  have hz : siloWallMeasure ν H {x | s x = 0} = 0 :=
    measure_mono_null (fun _ hx => not_lt.mpr (le_of_eq (Eq.symm hx))) (ae_iff.mp ho)
  rwa [setIntegral_measure_zero _ hz, add_zero] at ht

end WeakChimney

/-- **Theorem 5A, mobilized chimney.** The side uses true open-wall area
and the same perimeter and normal as the planar flux formula. The input
is either explicit compression on a general wall or local C² defining
functions. The result holds for any positive mobilization, in particular
throughout the range up to tan φ. No floor friction law is needed for the
signed moment estimate. The pure load consequences use zero moment or
the weak floor law with the effective coefficient. -/
theorem weak_chimney_mobilized {top : ChimneyFace B H 0} {bot : ChimneyFace B H H}
    (hB : IsOpen B) (hne : B.Nonempty) (hH : 0 < H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (hμ : 0 < μ)
    (hw : euclideanArea.restrict (siloWall B H) = siloWallMeasure ν H)
    (hdom : ∀ p ∈ B, vec2Norm p ≤ R) (hflux : PlanarFlux B ν n)
    (hu : ∀ᵐ p ∂ν, dotProduct p (n p) ≤ U)
    (h : WeakChimney B ν H σ (fun _ => (ρ * g) • eZ) side top bot)
    (hy : YieldField (siloDomain B H) σ φ 0)
    (hp : (∀ᵐ pz ∂wallArea ν H, vec2NormSq (n pz.1) = 1 ∧
      0 ≤ wallPressure n side pz) ∨ PlanarDefiningFunctions B ν n)
    (hm : ∀ᵐ pz ∂wallArea ν H, side (mkVec3 pz.1 pz.2) 2 = μ * wallPressure n side pz)
    (hl : ∀ᵐ pz ∂wallArea ν H, wallLateral n side pz = 0)
    (hM0 : top.M0 = 0) :
    let L := μ / U
    let β := 2 * L * K_minus φ (L * R)
    let Q := top.Q * Real.exp (-β * H) + ρ * g * volume.real B * ((1 - Real.exp (-β * H)) / β)
    0 < U ∧ 0 < L ∧ 0 < β ∧ 0 ≤ bot.F ∧ bot.F - L * bot.M ≤ Q ∧
    (bot.M = 0 → bot.F ≤ Q) ∧
    (bot.Coulomb 0 → bot.M = 0 ∧ bot.F ≤ Q) ∧
    ∀ μb : ℝ, 0 ≤ μb → bot.Coulomb μb →
      |bot.M| ≤ min μb (Real.tan φ) * R * bot.F ∧
      (L * R * min μb (Real.tan φ) < 1 →
        bot.F ≤ (1 / (1 - L * R * min μb (Real.tan φ))) * Q) := by
  intro L β Q
  obtain ⟨hU, hL, hβ, hmoment⟩ := h.moment hB hne hH hφ hμ hw hdom hflux hu hy hp hm hl
  rw [hM0, mul_zero, sub_zero] at hmoment
  have hcap := h.floor_coulomb hB (WeakChimney.base_bounded hdom) hH hw hφ hy
  have hs : bot.M = 0 → bot.F ≤ Q := by
    intro hz
    rwa [hz, mul_zero, sub_zero] at hmoment
  refine ⟨hU, hL, hβ, hcap.load, hmoment, hs, ?_, ?_⟩
  · intro hf
    have hz : bot.M = 0 := by simpa using hf.moment le_rfl hdom
    exact ⟨hz, hs hz⟩
  · intro μb hb hf
    have he : bot.Coulomb (min μb (Real.tan φ)) := by
      rw [min_def]
      split
      · exact hf
      · exact hcap
    have hbound := he.moment (le_min hb (tan_pos_of_mem_Ioo hφ).le) hdom
    refine ⟨hbound, fun hsmall => ?_⟩
    rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hsmall)]
    change bot.F - L * bot.M ≤ Q at hmoment
    linarith only [hmoment, mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound) hL.le]

end GranularArching
