-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Lemmas.MohrCoulomb
public import GranularArching.Theorems.GeometryIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar wedge and slit

Coordinates are (x,z), with z measured upwards from the base. All loads are per
unit depth. The weak formulation uses a symmetric two-dimensional stress and
tests both components of equilibrium. Boundary work uses the outward traction.

* `theorem_4_2_wedge_bracket` and `theorem_4_3_wedge_base_friction` use
  `wedge_moments`, obtained by slicing the domain, and the stress identities
  obtained by testing `Equilibrium` on a free wedge.
* `theorem_1B_slit` and `theorem_1B_slit_deep` take weak equilibrium on the
  eikonal subgraph and the Mohr--Coulomb inequality for its roof trace.
  The upward coordinate here is H minus the depth used in the silo.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace GranularArching.Planar

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Plane with horizontal coordinate first and height second. -/
abbrev Point := ℝ × ℝ

/-- Symmetric planar stress in the (x,z) basis, positive in compression. -/
structure Stress where
  xx : ℝ
  xz : ℝ
  zz : ℝ

/-- Cohesionless Mohr--Coulomb in the plane. Twice the Mohr circle radius
is at most twice the mean compression times the sine of the friction angle. -/
def MohrCoulomb (φ : ℝ) (s : Stress) : Prop :=
  Real.sqrt ((s.xx - s.zz) ^ 2 + 4 * s.xz ^ 2) ≤ (s.xx + s.zz) * Real.sin φ

/-- In terms of the two principal stresses (mean ± radius), this is the
positive semidefinite Rankine cone with the same K_p as in three dimensions. -/
theorem mohrCoulomb_iff_principal {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2) (s : Stress) :
    let m := (s.xx + s.zz) / 2
    let r := Real.sqrt ((s.xx - s.zz) ^ 2 + 4 * s.xz ^ 2) / 2
    MohrCoulomb φ s ↔ 0 ≤ m - r ∧ m + r ≤ K_p φ * (m - r) := by
  intro m r
  have hs := sin_pos_of_mem_Ioo hφ
  have hs' := sin_lt_one_of_mem_Ioo hφ
  have hr : 0 ≤ r := by unfold r; positivity
  have he : MohrCoulomb φ s ↔ r ≤ m * Real.sin φ := by
    unfold MohrCoulomb r m
    constructor <;> intro h <;> linarith
  rw [K_p, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hs'), he]
  constructor
  · intro h
    have hm := nonneg_of_mul_nonneg_left (hr.trans h) hs
    exact ⟨sub_nonneg.mpr (h.trans (mul_le_of_le_one_right hm hs'.le)), by linarith⟩
  · rintro ⟨_, h⟩
    linarith

theorem MohrCoulomb.bracket {φ : ℝ} (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {s : Stress} (h : MohrCoulomb φ s) :
    K_a φ * s.zz ≤ s.xx ∧ s.xx ≤ K_p φ * s.zz := by
  have hdiff : |s.xx - s.zz| ≤ (s.xx + s.zz) * Real.sin φ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact le_trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) h
  obtain ⟨hl, hu⟩ := abs_le.mp hdiff
  have hs := sin_pos_of_mem_Ioo hφ
  have hs' := sin_lt_one_of_mem_Ioo hφ
  unfold K_a K_p
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    le_div_iff₀ (by linarith : 0 < 1 - Real.sin φ)]
  constructor <;> linarith

/-- Interior of the subgraph over the open base interval. -/
def solid (L : ℝ) (h : ℝ → ℝ) : Set Point :=
  {q | q.1 ∈ Ioo (-L) L ∧ q.2 ∈ Ioo 0 (h q.1)}

/-- Virtual work density of a test displacement (u,v). -/
def power (u v : Point → ℝ) (q : Point) (s : Stress) : ℝ :=
  fderiv ℝ u q (1, 0) * s.xx +
  (fderiv ℝ u q (0, 1) + fderiv ℝ v q (1, 0)) * s.xz +
  fderiv ℝ v q (0, 1) * s.zz

/-- Weak equilibrium with constant specific weight γ = ρg. The outward
traction on the base is (τ,-p). On the graph, r is the outward traction
times the arc length factor, so the integration variable is x on both
faces. The free surface case has r = 0. No end walls are present. -/
structure Equilibrium (L : ℝ) (h : ℝ → ℝ) (γ : ℝ) (σ : Point → Stress)
    (p τ : ℝ → ℝ) (r : ℝ → Point) : Prop where
  intXX : IntegrableOn (fun q => (σ q).xx) (solid L h)
  intXZ : IntegrableOn (fun q => (σ q).xz) (solid L h)
  intZZ : IntegrableOn (fun q => (σ q).zz) (solid L h)
  intP : IntegrableOn p (Icc (-L) L)
  intShear : IntegrableOn τ (Icc (-L) L)
  intRoof : IntegrableOn r (Icc (-L) L)
  test : ∀ u v : Point → ℝ, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
    (∫ q in solid L h, power u v q (σ q)) =
      γ * (∫ q in solid L h, v q) +
      (∫ x in Icc (-L) L, u (x, 0) * τ x - v (x, 0) * p x) +
      (∫ x in Icc (-L) L, u (x, h x) * (r x).1 + v (x, h x) * (r x).2)

/-! ## Weak balance and stress moments -/

variable {L H γ φ θ μ : ℝ} {h : ℝ → ℝ} {σ : Point → Stress}
  {p τ : ℝ → ℝ} {r : ℝ → Point}

/-- Testing with a uniform vertical displacement recovers the total force. -/
theorem Equilibrium.force (e : Equilibrium L h γ σ p τ r) :
    (∫ x in Icc (-L) L, p x) =
      γ * (∫ _ in solid L h, (1 : ℝ)) + (∫ x in Icc (-L) L, (r x).2) := by
  have ht := e.test (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const
  have hc (q : Point) : power (fun _ => 0) (fun _ => 1) q (σ q) = 0 := by
    simp [power]
  simp only [hc, integral_zero, zero_mul, one_mul, zero_sub, integral_neg, zero_add] at ht
  linarith

private lemma power_z_sq (q : Point) (s : Stress) :
    power (fun _ => 0) (fun y => y.2 ^ 2) q s = 2 * (q.2 * s.zz) := by
  have hz := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2
  simp [power, hz.fderiv]
  ring

private lemma power_mixed (q : Point) (s : Stress) :
    power (fun y => (-2) * (y.1 * y.2)) (fun y => y.1 ^ 2) q s =
      (-2) * (q.2 * s.xx) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  simp only [power, ((hx.fun_mul hz).const_mul (-2)).fderiv, (hx.pow 2).fderiv]
  simp
  ring

/-- Planar Theorem 4(1). The mixed test (-2xz,x²) cancels the two shear
terms pointwise by symmetry. No yield or friction law is used here. -/
theorem theorem_4_1_identities (e : Equilibrium L h γ σ p τ 0) :
    (∫ q in solid L h, (σ q).zz) = γ * (∫ q in solid L h, q.2) ∧
    2 * (∫ q in solid L h, q.2 * (σ q).zz) = γ * (∫ q in solid L h, q.2 ^ 2) ∧
    (∫ x in Icc (-L) L, x ^ 2 * p x) = γ * (∫ q in solid L h, q.1 ^ 2) +
      2 * (∫ q in solid L h, q.2 * (σ q).xx) ∧
    (∫ x in Icc (-L) L, x * τ x) = (∫ q in solid L h, (σ q).xx) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := e.test (fun _ => 0) Prod.snd contDiff_const (by fun_prop)
    simpa [power, fderiv_snd] using ht
  · have ht := e.test (fun _ => 0) (fun y => y.2 ^ 2) contDiff_const (by fun_prop)
    simpa [power_z_sq, integral_const_mul] using ht
  · have ht := e.test (fun y => (-2) * (y.1 * y.2)) (fun y => y.1 ^ 2)
      (by fun_prop) (by fun_prop)
    simp only [power_mixed, integral_const_mul] at ht
    simp [integral_neg] at ht
    linarith
  · have ht := e.test Prod.fst (fun _ => 0) (by fun_prop) contDiff_const
    simpa [power, fderiv_fst] using ht.symm

/-! ## Integrating the planar domain -/

lemma measurableSet_solid (L : ℝ) (hh : Continuous h) : MeasurableSet (solid L h) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hh.measurable.comp measurable_fst)))

private lemma integral_open {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Fubini for a continuous integrand on the actual planar subgraph. -/
theorem integral_solid (hL : 0 < L) (hh : Continuous h)
    (hb : ∀ x ∈ Ioo (-L) L, 0 ≤ h x ∧ h x ≤ H)
    {f : Point → ℝ} (hf : Continuous f) :
    (∫ q in solid L h, f q) = ∫ x in (-L)..L, ∫ z in (0 : ℝ)..h x, f (x, z) := by
  have hm := measurableSet_solid L hh
  have hi : IntegrableOn f (solid L h) volume := by
    apply (hf.integrableOn_Icc (a := (-L, 0)) (b := (L, H))).mono_set
    intro q hq
    exact ⟨⟨hq.1.1.le, hq.2.1.le⟩, ⟨hq.1.2.le, hq.2.2.le.trans (hb _ hq.1).2⟩⟩
  have hp : Integrable ((solid L h).indicator f)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hi.integrable_indicator hm
  rw [← integral_indicator hm, ← integral_open (by linarith : -L ≤ L),
    ← integral_indicator measurableSet_Ioo]
  change (∫ q, (solid L h).indicator f q ∂(volume.prod volume)) = _
  rw [integral_prod _ hp]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioo (-L) L
  · rw [indicator_of_mem hx, ← integral_open (hb x hx).1, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with z
    simp [Set.indicator, solid, -Set.mem_Ioo, hx]
  · rw [indicator_of_notMem hx]
    simp [Set.indicator, solid, -Set.mem_Ioo, hx]

/-- Triangular profile of height H and half-width L. -/
def wedgeHeight (L H x : ℝ) : ℝ := H * (1 - |x| / L)

lemma continuous_wedgeHeight (L H : ℝ) : Continuous (wedgeHeight L H) := by
  unfold wedgeHeight
  fun_prop

lemma wedgeHeight_bounds (hL : 0 < L) (hH : 0 < H) :
    ∀ x ∈ Ioo (-L) L, 0 ≤ wedgeHeight L H x ∧ wedgeHeight L H x ≤ H := by
  intro x hx
  have h1 := (div_lt_one hL).mpr (abs_lt.mpr hx)
  have h0 : 0 ≤ |x| / L := by positivity
  unfold wedgeHeight
  constructor
  · exact mul_nonneg hH.le (by linarith)
  · exact mul_le_of_le_one_right hH.le (by linarith)

/-- Fold a symmetric integral onto the right half of the base. -/
private lemma integral_even (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) :
    (∫ x in (-L)..L, f x) = 2 * ∫ x in (0 : ℝ)..L, f x := by
  have hl := intervalIntegral.integral_comp_neg (a := 0) (b := L) f
  simp only [he, neg_zero] at hl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-L) 0) (hf.intervalIntegrable 0 L), ← hl, two_mul]

private lemma wedge_slice (hL : 0 < L) (hH : 0 < H)
    {f : Point → ℝ} (hf : Continuous f) (g : ℝ → ℝ → ℝ)
    (hg : Continuous (fun x => g x (wedgeHeight L H x)))
    (he : ∀ x y, g (-x) y = g x y)
    (hg' : ∀ x y, (∫ z in (0 : ℝ)..y, f (x, z)) = g x y) :
    (∫ q in solid L (wedgeHeight L H), f q) =
      2 * ∫ x in (0 : ℝ)..L, g x (H * (1 - x / L)) := by
  rw [integral_solid hL (continuous_wedgeHeight _ _) (wedgeHeight_bounds hL hH) hf]
  simp_rw [hg']
  rw [integral_even L hg (fun x => by simp [wedgeHeight, he])]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hL.le] at hx
  simp [wedgeHeight, abs_of_nonneg hx.1]

/-- Area and unnormalized first and second moments of the wedge as
two-dimensional Lebesgue integrals. -/
theorem wedge_moments (hL : 0 < L) (hH : 0 < H) :
    let Ω := solid L (wedgeHeight L H)
    (∫ _ in Ω, (1 : ℝ)) = L * H ∧
    (∫ q in Ω, q.2) = H / 3 * (L * H) ∧
    (∫ q in Ω, q.1 ^ 2) = L ^ 2 / 6 * (L * H) ∧
    (∫ q in Ω, q.2 ^ 2) = H ^ 2 / 6 * (L * H) := by
  dsimp only
  have hgeom := wedge_geometric_moments hL hH
  dsimp only at hgeom
  obtain ⟨ha, hz, hxx, hzz⟩ := hgeom
  rw [ha, div_eq_iff (by positivity)] at hz hxx hzz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wedge_slice hL hH (f := fun _ => 1) continuous_const (fun _ y => y)
      (continuous_wedgeHeight _ _) (by intros; rfl) (by intros; simp)]
    exact ha
  · rw [wedge_slice hL hH (f := Prod.snd) continuous_snd (fun _ y => 1 / 2 * y ^ 2)
      (by unfold wedgeHeight; fun_prop) (by intros; rfl)
      (by intro x y; simp [integral_id]; ring)]
    rw [hz]
    ring
  · rw [wedge_slice hL hH (f := fun q => q.1 ^ 2) (by fun_prop) (fun x y => x ^ 2 * y)
      (by unfold wedgeHeight; fun_prop) (by intros; simp)
      (by intro x y; simp [mul_comm])]
    rw [hxx]
    ring
  · rw [wedge_slice hL hH (f := fun q => q.2 ^ 2) (by fun_prop) (fun _ y => 1 / 3 * y ^ 3)
      (by unfold wedgeHeight; fun_prop) (by intros; rfl)
      (by intro x y; norm_num [integral_pow]; ring)]
    rw [hzz]
    ring

/-! ## The footprint cap from weak equilibrium -/

lemma MohrCoulomb.diagonal_nonneg (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {s : Stress} (hs : MohrCoulomb φ s) : 0 ≤ s.xx ∧ 0 ≤ s.zz := by
  obtain ⟨hl, hu⟩ := hs.bracket hφ
  have hz : 0 ≤ s.zz := by
    by_contra! hneg
    have hk := lt_trans (K_a_lt_one hφ) (K_p_gt_one hφ)
    exact (mul_lt_mul_of_neg_right hk hneg).not_ge (hl.trans hu)
  exact ⟨(mul_nonneg (K_a_pos hφ).le hz).trans hl, hz⟩

private lemma power_cap (L a : ℝ) (q : Point) (s : Stress) :
    power (fun y => -2 * y.1 * Real.exp (-a * y.2))
      (fun y => a * (L ^ 2 - y.1 ^ 2) * Real.exp (-a * y.2)) q s =
    -(Real.exp (-a * q.2) * (2 * s.xx + a ^ 2 * (L ^ 2 - q.1 ^ 2) * s.zz)) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have he := (hz.const_mul (-a)).exp
  have hu := (hx.const_mul (-2)).fun_mul he
  have hv := (((hx.pow 2).const_sub (L ^ 2)).const_mul a).fun_mul he
  simp only [power, hu.fderiv, hv.fderiv]
  simp
  ring

private lemma int_sq_pressure (hp : IntegrableOn p (Icc (-L) L)) :
    IntegrableOn (fun x => x ^ 2 * p x) (Icc (-L) L) :=
  IntegrableOn.continuousOn_mul (by fun_prop) hp isCompact_Icc

private lemma int_shear_moment (ht : IntegrableOn τ (Icc (-L) L)) :
    IntegrableOn (fun x => x * τ x) (Icc (-L) L) :=
  IntegrableOn.continuousOn_mul (by fun_prop) ht isCompact_Icc

/-- The footprint cap follows even without a separate pressure sign hypothesis.
For each a > 0 use (-2x, a(L²-x²)) times exp(-az). Its symmetric gradient
is diagonal and nonpositive. The boundary shear term is independent of a,
while the moment excess is multiplied by a. -/
theorem Equilibrium.geom_cap (hγ : 0 ≤ γ) (hh : Continuous h)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (e : Equilibrium L h γ σ p τ 0)
    (hMC : ∀ᵐ q ∂volume.restrict (solid L h), MohrCoulomb φ (σ q)) :
    (∫ x in Icc (-L) L, x ^ 2 * p x) ≤ L ^ 2 * (∫ x in Icc (-L) L, p x) := by
  let M := (∫ x in Icc (-L) L, x ^ 2 * p x) - L ^ 2 * (∫ x in Icc (-L) L, p x)
  let T := 2 * (∫ x in Icc (-L) L, x * τ x)
  have hbound (a : ℝ) (ha : 0 < a) : a * M ≤ T := by
    let u := fun q : Point => -2 * q.1 * Real.exp (-a * q.2)
    let v := fun q : Point => a * (L ^ 2 - q.1 ^ 2) * Real.exp (-a * q.2)
    have ht := e.test u v (by unfold u; fun_prop) (by unfold v; fun_prop)
    have hsq : ∀ᵐ q ∂volume.restrict (solid L h), 0 ≤ L ^ 2 - q.1 ^ 2 := by
      filter_upwards [ae_restrict_mem (measurableSet_solid L hh)] with q hq
      exact sub_nonneg.mpr (sq_le_sq.mpr
        ((abs_lt.mpr hq.1).le.trans (le_abs_self L)))
    have hp : (∫ q in solid L h, power u v q (σ q)) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hsq, hMC] with q hq hs
      obtain ⟨hx, hz⟩ := hs.diagonal_nonneg hφ
      unfold u v
      rw [power_cap]
      exact neg_nonpos.mpr (by positivity)
    have hb : 0 ≤ γ * (∫ q in solid L h, v q) := by
      apply mul_nonneg hγ
      apply integral_nonneg_of_ae
      filter_upwards [hsq] with q hq
      unfold v
      positivity
    have hbase : (∫ x in Icc (-L) L, u (x, 0) * τ x - v (x, 0) * p x) =
        a * M - T := by
      have hf : (fun x => u (x, 0) * τ x - v (x, 0) * p x) =
          fun x => a * (x ^ 2 * p x - L ^ 2 * p x) - 2 * (x * τ x) := by
        ext x
        simp [u, v]
        ring
      have hi : IntegrableOn (fun x => x ^ 2 * p x - L ^ 2 * p x) (Icc (-L) L) :=
        (int_sq_pressure e.intP).sub (e.intP.const_mul (L ^ 2))
      rw [hf, integral_sub (hi.const_mul a) ((int_shear_moment e.intShear).const_mul 2),
        integral_const_mul, integral_const_mul, integral_sub (int_sq_pressure e.intP)
          (e.intP.const_mul (L ^ 2)), integral_const_mul]
    rw [hbase] at ht
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      integral_zero] at ht
    linarith
  by_contra! hex
  have hm : 0 < M := sub_pos.mpr hex
  have hb := hbound ((|T| + 1) / M) (by positivity)
  rw [div_mul_cancel₀ _ hm.ne'] at hb
  linarith [le_abs_self T]

/-! ## Material bounds -/

private lemma int_height_mul {f : Point → ℝ} (hh : Continuous h)
    (hb : ∀ x ∈ Ioo (-L) L, h x ≤ H) (hi : IntegrableOn f (solid L h)) :
    IntegrableOn (fun q => q.2 * f q) (solid L h) := by
  refine Integrable.bdd_mul (c := H) hi continuous_snd.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_solid L hh)] with q hq
  rw [Real.norm_eq_abs, abs_of_pos hq.2.1]
  exact hq.2.2.le.trans (hb _ hq.1)

/-- Planar material bracket before normalization. Only one horizontal
normal stress enters the bound. -/
theorem Equilibrium.moment_bounds (hh : Continuous h) (hb : ∀ x ∈ Ioo (-L) L, h x ≤ H)
    (hφ : 0 < φ ∧ φ < Real.pi / 2) (e : Equilibrium L h γ σ p τ 0)
    (hMC : ∀ᵐ q ∂volume.restrict (solid L h), MohrCoulomb φ (σ q)) :
    let X := γ * (∫ q in solid L h, q.1 ^ 2)
    let Z := γ * (∫ q in solid L h, q.2 ^ 2)
    X + K_a φ * Z ≤ (∫ x in Icc (-L) L, x ^ 2 * p x) ∧
    (∫ x in Icc (-L) L, x ^ 2 * p x) ≤ X + K_p φ * Z := by
  have hx := int_height_mul hh hb e.intXX
  have hz := int_height_mul hh hb e.intZZ
  have hpair : ∀ᵐ q ∂volume.restrict (solid L h),
      K_a φ * (q.2 * (σ q).zz) ≤ q.2 * (σ q).xx ∧
      q.2 * (σ q).xx ≤ K_p φ * (q.2 * (σ q).zz) := by
    filter_upwards [ae_restrict_mem (measurableSet_solid L hh), hMC] with q hq hs
    obtain ⟨hl, hu⟩ := hs.bracket hφ
    rw [mul_left_comm (K_a φ), mul_left_comm (K_p φ)]
    exact ⟨mul_le_mul_of_nonneg_left hl hq.2.1.le, mul_le_mul_of_nonneg_left hu hq.2.1.le⟩
  have hl := integral_mono_ae (hz.const_mul (K_a φ)) hx (hpair.mono fun _ hq => hq.1)
  have hu := integral_mono_ae hx (hz.const_mul (K_p φ)) (hpair.mono fun _ hq => hq.2)
  rw [integral_const_mul] at hl hu
  obtain ⟨_, hz2, hbase, _⟩ := theorem_4_1_identities e
  dsimp only
  rw [hbase, ← hz2]
  constructor <;> linarith

/-- First shear moment forced by the material, in terms of the first
vertical moment of the body weight. -/
theorem Equilibrium.shear_lower (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (e : Equilibrium L h γ σ p τ 0)
    (hMC : ∀ᵐ q ∂volume.restrict (solid L h), MohrCoulomb φ (σ q)) :
    K_a φ * (γ * (∫ q in solid L h, q.2)) ≤ ∫ x in Icc (-L) L, x * τ x := by
  obtain ⟨hz, _, _, ht⟩ := theorem_4_1_identities e
  rw [ht, ← hz, ← integral_const_mul]
  exact integral_mono_ae (e.intZZ.const_mul (K_a φ)) e.intXX
    (hMC.mono fun _ hs => (hs.bracket hφ).1)

/-- Cauchy--Schwarz in its quadratic form. For every t ≥ 0 the integrand
bound uses 2t|x| ≤ x² + t² and 0 ≤ μp, including the case μ = 0. -/
theorem Equilibrium.shear_upper (e : Equilibrium L h γ σ p τ 0)
    (hfr : ∀ᵐ x ∂volume.restrict (Icc (-L) L), |τ x| ≤ μ * p x)
    {t : ℝ} (ht : 0 ≤ t) :
    2 * t * (∫ x in Icc (-L) L, x * τ x) ≤
      μ * ((∫ x in Icc (-L) L, x ^ 2 * p x) + t ^ 2 * (∫ x in Icc (-L) L, p x)) := by
  have hi : IntegrableOn (fun x => x ^ 2 * p x + t ^ 2 * p x) (Icc (-L) L) :=
    (int_sq_pressure e.intP).add (e.intP.const_mul _)
  rw [← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2),
    ← integral_add (int_sq_pressure e.intP) (e.intP.const_mul _), ← integral_const_mul μ]
  refine integral_mono_ae ((int_shear_moment e.intShear).const_mul _) (hi.const_mul _) ?_
  filter_upwards [hfr] with x hx
  calc
    2 * t * (x * τ x) ≤ 2 * t * (|x| * |τ x|) := by
      rw [← abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ 2 * t * |x| * (μ * p x) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ (x ^ 2 + t ^ 2) * (μ * p x) := by
      apply mul_le_mul_of_nonneg_right _ ((abs_nonneg _).trans hx)
      nlinarith only [sq_nonneg (|x| - t), sq_abs x]
    _ = μ * (x ^ 2 * p x + t ^ 2 * p x) := by ring

/-! ## Theorem 4 for a wedge of slope θ -/

/-- Basal second moment divided by total basal force, in units of length squared. -/
def basalMoment (L : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ x in Icc (-L) L, x ^ 2 * p x) / (∫ x in Icc (-L) L, p x)

/-- The total basal load of the free wedge is its weight. -/
theorem Equilibrium.wedge_force (hL : 0 < L) (hH : 0 < H)
    (e : Equilibrium L (wedgeHeight L H) γ σ p τ 0) :
    (∫ x in Icc (-L) L, p x) = γ * (L * H) := by
  rw [e.force, (wedge_moments hL hH).1]
  simp

/-- Theorem 4(2), planar wedge. The stress and pressure may be asymmetric.
Neither basal friction nor a basal pressure sign condition is assumed. -/
theorem theorem_4_2_wedge_bracket (hL : 0 < L) (hγ : 0 < γ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (e : Equilibrium L (wedgeHeight L (L * Real.tan θ)) γ σ p τ 0)
    (hMC : ∀ᵐ q ∂volume.restrict (solid L (wedgeHeight L (L * Real.tan θ))),
      MohrCoulomb φ (σ q)) :
    1 / 6 + 1 / 6 * K_a φ * Real.tan θ ^ 2 ≤ basalMoment L p / L ^ 2 ∧
    basalMoment L p / L ^ 2 ≤ min 1 (1 / 6 + 1 / 6 * K_p φ * Real.tan θ ^ 2) := by
  have hH := mul_pos hL (tan_pos_of_mem_Ioo hθ)
  have hW := mul_pos hγ (mul_pos hL hH)
  have hh := continuous_wedgeHeight L (L * Real.tan θ)
  have hc := e.geom_cap hγ.le hh hφ hMC
  rw [e.wedge_force hL hH] at hc
  have hb := e.moment_bounds hh (fun x hx => (wedgeHeight_bounds hL hH x hx).2) hφ hMC
  obtain ⟨_, _, hxx, hzz⟩ := wedge_moments hL hH
  dsimp only at hb
  rw [hxx, hzz] at hb
  unfold basalMoment
  rw [e.wedge_force hL hH]
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos hL), le_div_iff₀ hW]
    linarith only [hb.1]
  · rw [div_le_iff₀ (sq_pos_of_pos hL), div_le_iff₀ hW, one_mul]
    exact hc
  · rw [div_le_iff₀ (sq_pos_of_pos hL), div_le_iff₀ hW]
    linarith only [hb.2]

/-- Theorem 4(3), planar wedge. Use the smaller upper bound on the basal
moment to choose t in the quadratic estimate. -/
theorem theorem_4_3_wedge_base_friction (hL : 0 < L) (hγ : 0 < γ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (e : Equilibrium L (wedgeHeight L (L * Real.tan θ)) γ σ p τ 0)
    (hMC : ∀ᵐ q ∂volume.restrict (solid L (wedgeHeight L (L * Real.tan θ))),
      MohrCoulomb φ (σ q))
    (hμ : 0 ≤ μ)
    (hfr : ∀ᵐ x ∂volume.restrict (Icc (-L) L), |τ x| ≤ μ * p x) :
    (K_a φ * Real.tan θ / 3) /
      Real.sqrt (min 1 (1 / 6 + 1 / 6 * K_p φ * Real.tan θ ^ 2)) ≤ μ ∧ 0 < μ := by
  let C := min 1 (1 / 6 + 1 / 6 * K_p φ * Real.tan θ ^ 2)
  let t := L * Real.sqrt C
  let W := γ * (L * (L * Real.tan θ))
  have hH := mul_pos hL (tan_pos_of_mem_Ioo hθ)
  have hW : 0 < W := mul_pos hγ (mul_pos hL hH)
  have hC : 0 < C := by
    have hk := K_p_pos hφ
    exact lt_min zero_lt_one (by positivity)
  have ht : 0 < t := mul_pos hL (Real.sqrt_pos.mpr hC)
  have hw := e.wedge_force hL hH
  have hcap : (∫ x in Icc (-L) L, x ^ 2 * p x) ≤ t ^ 2 * W := by
    have hc := (theorem_4_2_wedge_bracket hL hγ hθ hφ e hMC).2
    unfold basalMoment at hc
    rw [hw, div_le_iff₀ (sq_pos_of_pos hL), div_le_iff₀ hW] at hc
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt hC.le, mul_comm (L ^ 2)]
    exact hc
  have hlo := e.shear_lower hφ hMC
  rw [(wedge_moments hL hH).2.1] at hlo
  have hup := e.shear_upper hfr ht.le
  rw [hw] at hup
  have hmoment : (∫ x in Icc (-L) L, x * τ x) ≤ μ * t * W := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
    calc
      _ ≤ _ := hup
      _ ≤ μ * (t ^ 2 * W + t ^ 2 * W) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hcap _) hμ
      _ = _ := by ring
  have hbound : (K_a φ * Real.tan θ / 3) / Real.sqrt C ≤ μ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hC)]
    apply le_of_mul_le_mul_right _ (mul_pos hL hW)
    have h := hlo.trans hmoment
    dsimp only [t, W] at h ⊢
    linarith only [h]
  refine ⟨hbound, lt_of_lt_of_le ?_ hbound⟩
  exact div_pos (div_pos (mul_pos (K_a_pos hφ) (tan_pos_of_mem_Ioo hθ))
    (by norm_num)) (Real.sqrt_pos.mpr hC)

private lemma integral_closed {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Icc a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

/-- The planar hydrostatic profile has the pure geometric second moment. -/
theorem wedge_hydrostatic_moment (hL : 0 < L) (hH : 0 < H) (hγ : 0 < γ)
    (hp : ∀ᵐ x ∂volume.restrict (Icc (-L) L), p x = γ * wedgeHeight L H x) :
    basalMoment L p / L ^ 2 = 1 / 6 := by
  have hslice (f : ℝ → ℝ) (hf : Continuous f) :
      (∫ x in Icc (-L) L, f x * p x) =
      γ * (∫ q in solid L (wedgeHeight L H), f q.1) := by
    have heq : (fun x => f x * p x) =ᵐ[volume.restrict (Icc (-L) L)]
        (fun x => γ * (wedgeHeight L H x * f x)) := by
      filter_upwards [hp] with x hx
      rw [hx]
      ring
    rw [integral_congr_ae heq, integral_const_mul, integral_closed (by linarith : -L ≤ L),
      integral_solid (f := fun q => f q.1) hL (continuous_wedgeHeight _ _) (wedgeHeight_bounds hL hH)
        (hf.comp continuous_fst)]
    simp [smul_eq_mul]
  have ha := hslice (fun _ => 1) continuous_const
  simp only [one_mul] at ha
  obtain ⟨ha', _, hx, _⟩ := wedge_moments hL hH
  unfold basalMoment
  rw [ha, ha', hslice (fun x => x ^ 2) (by fun_prop), hx]
  field_simp

/-- No equilibrated cohesionless wedge can have hydrostatic basal pressure. -/
theorem theorem_4_2_wedge_hydrostatic_exclusion (hL : 0 < L) (hγ : 0 < γ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (e : Equilibrium L (wedgeHeight L (L * Real.tan θ)) γ σ p τ 0)
    (hMC : ∀ᵐ q ∂volume.restrict (solid L (wedgeHeight L (L * Real.tan θ))),
      MohrCoulomb φ (σ q)) :
    ¬ (∀ᵐ x ∂volume.restrict (Icc (-L) L), p x = γ * wedgeHeight L (L * Real.tan θ) x) := by
  intro hp
  have ht := tan_pos_of_mem_Ioo hθ
  have hk := K_a_pos hφ
  have hl := (theorem_4_2_wedge_bracket hL hγ hθ hφ e hMC).1
  rw [wedge_hydrostatic_moment hL (mul_pos hL ht) hγ hp] at hl
  exact (lt_add_of_pos_right _ (by positivity)).not_ge hl

/-! ## Theorem 1B for the planar slit -/

variable {W c : ℝ} {t : ℝ → Point}

/-- Height above the base of the eikonal graph for a slit of width 2W.
The horizontal distance to the nearer edge is W - |x|. -/
def slitHeight (W H φ x : ℝ) : ℝ := min H ((W - |x|) / Real.tan φ)

/-- Horizontal part of the graph. The finitely many transition points can
be assigned to either face and here belong to the sloping part. -/
def slitCap (W H φ : ℝ) : Set ℝ :=
  {x ∈ Icc (-W) W | H < (W - |x|) / Real.tan φ}

/-- Outward traction t per unit arc length converted to force per dx.
The sloping faces have arc length factor 1/sin φ. -/
def slitDensity (W H φ : ℝ) (t : ℝ → Point) (x : ℝ) : Point :=
  if H < (W - |x|) / Real.tan φ then t x else (1 / Real.sin φ) • t x

/-- On a sloped face with outward normal (d cos φ, sin φ) and tangent
(-d sin φ, cos φ), impose the normal and tangential trace inequalities.
Here d is the horizontal sign, and the choice at the ridge is immaterial. -/
def RoofTrace (φ c x : ℝ) (t : Point) : Prop :=
  let d : ℝ := if x < 0 then -1 else 1
  let N := d * Real.cos φ * t.1 + Real.sin φ * t.2
  let T := -d * Real.sin φ * t.1 + Real.cos φ * t.2
  (-c / Real.tan φ ≤ N) ∧ |T| ≤ N * Real.tan φ + c

/-- Lower bound on the upward component of sloping-face force per dx. -/
lemma RoofTrace.vertical (hφ : 0 < φ ∧ φ < Real.pi / 2)
    {x : ℝ} {v : Point} (ht : RoofTrace φ c x v) :
    -(c / Real.tan φ) ≤ (1 / Real.sin φ) * v.2 := by
  let d : ℝ := if x < 0 then -1 else 1
  let N := d * Real.cos φ * v.1 + Real.sin φ * v.2
  let T := -d * Real.sin φ * v.1 + Real.cos φ * v.2
  have hproj : Real.sin φ * N + Real.cos φ * T = v.2 := by
    dsimp [N, T]
    linear_combination v.2 * Real.sin_sq_add_cos_sq φ
  have hs := sin_pos_of_mem_Ioo hφ
  have hc := cos_pos_of_mem_Ioo hφ
  have hb : -(N * Real.tan φ + c) ≤ T := (abs_le.mp ht.2).1
  have hmul : Real.tan φ * Real.cos φ = Real.sin φ := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
  have hv : -(c * Real.cos φ) ≤ v.2 := by
    linarith only [hproj, mul_le_mul_of_nonneg_left hb hc.le, congrArg (N * ·) hmul]
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, ← neg_div, div_mul_eq_mul_div,
    one_mul]
  exact div_le_div_of_nonneg_right hv hs.le

/-- Area of the eikonal subgraph, including a possible flat cap. -/
theorem slit_area (hW : 0 < W) (hH : 0 ≤ H) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    (∫ _ in solid W (slitHeight W H φ), (1 : ℝ)) =
      ∫ x in Icc (-W) W, slitHeight W H φ x := by
  have hh : Continuous (slitHeight W H φ) := by unfold slitHeight; fun_prop
  have hb : ∀ x ∈ Ioo (-W) W, 0 ≤ slitHeight W H φ x ∧ slitHeight W H φ x ≤ H := by
    intro x hx
    exact ⟨le_min hH (div_nonneg (sub_nonneg.mpr (abs_lt.mpr hx).le)
      (tan_pos_of_mem_Ioo hφ).le), min_le_left _ _⟩
  rw [integral_solid hW hh hb (f := fun _ => 1) continuous_const,
    integral_closed (by linarith : -W ≤ W)]
  simp

/-- Theorem 1B for a slit of finite depth and cohesion c. The upward
coordinate makes the second component of the outward cap traction the
surcharge. Only the sloping part requires the plane-traction inequality.
The balance is on the interior eikonal region with the actual floor trace. -/
theorem theorem_1B_slit (hW : 0 < W) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (e : Equilibrium W (slitHeight W H φ) γ σ p τ (slitDensity W H φ t))
    (hroof : ∀ᵐ x ∂volume.restrict (Icc (-W) W \ slitCap W H φ), RoofTrace φ c x (t x)) :
    γ * (∫ x in Icc (-W) W, slitHeight W H φ x) + (∫ x in slitCap W H φ, (t x).2) -
      c / Real.tan φ * volume.real (Icc (-W) W \ slitCap W H φ) ≤ ∫ x in Icc (-W) W, p x := by
  let B := Icc (-W) W
  let C := slitCap W H φ
  let R := B \ C
  let f := fun x => (slitDensity W H φ t x).2
  have hm : MeasurableSet C := by
    have hh : Continuous (fun x : ℝ => (W - |x|) / Real.tan φ) := by fun_prop
    exact measurableSet_Icc.inter (measurableSet_lt measurable_const hh.measurable)
  have hCB : C ⊆ B := fun _ hx => hx.1
  have hRB : R ⊆ B := sdiff_subset
  have hi : IntegrableOn f B := Integrable.snd e.intRoof
  have hcap : (∫ x in C, f x) = ∫ x in C, (t x).2 := by
    apply setIntegral_congr_fun hm
    intro x hx
    simp [f, slitDensity, hx.2]
  have hsl : ∀ᵐ x ∂volume.restrict R, -(c / Real.tan φ) ≤ f x := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hm), hroof] with x hx ht
    have hnot : ¬ H < (W - |x|) / Real.tan φ := fun hlt => hx.2 ⟨hx.1, hlt⟩
    simpa [f, slitDensity, hnot, smul_eq_mul] using ht.vertical hφ
  have hfin : volume R ≠ ⊤ := (measure_lt_top_mono hRB (by unfold B; finiteness)).ne
  have hbound : (∫ _ in R, -(c / Real.tan φ)) ≤ ∫ x in R, f x :=
    integral_mono_ae (integrableOn_const hfin) (hi.mono_set hRB) hsl
  rw [setIntegral_const, smul_eq_mul, setIntegral_sdiff hm hi hCB, hcap] at hbound
  rw [e.force, slit_area hW hH.le hφ]
  dsimp only [R, C, B, f] at hbound
  linarith only [hbound]

/-- At and beyond the critical depth the cap is empty, and the integral
of the roof height is the area of the untruncated triangle. -/
theorem slit_deep_geometry (hW : 0 < W) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : W / Real.tan φ ≤ H) :
    slitCap W H φ = ∅ ∧
    (∫ x in Icc (-W) W, slitHeight W H φ x) = W ^ 2 / Real.tan φ := by
  have hm (x : ℝ) : (W - |x|) / Real.tan φ ≤ H :=
    (div_le_div_of_nonneg_right (sub_le_self _ (abs_nonneg x))
      (tan_pos_of_mem_Ioo hφ).le).trans hdeep
  refine ⟨eq_empty_iff_forall_notMem.mpr (fun x hx => (hm x).not_gt hx.2), ?_⟩
  have hh : Continuous (slitHeight W H φ) := by unfold slitHeight; fun_prop
  rw [integral_closed (by linarith : -W ≤ W),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (-W) 0) (hh.intervalIntegrable 0 W),
    ← eikonal_volume_slit (φ := φ) hW.le]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (neg_nonpos.mpr hW.le)] at hx
    rw [slitHeight, min_eq_right (hm x), abs_of_nonpos hx.2, sub_neg_eq_add]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hW.le] at hx
    rw [slitHeight, min_eq_right (hm x), abs_of_nonneg hx.1]

/-- Theorem 1B, deep cohesionless planar slit. The floor force per unit
length is at least γ W² cot φ for a slit of width 2W, independently of
floor and wall friction. Equality of depth and critical depth is included. -/
theorem theorem_1B_slit_deep (hW : 0 < W) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hdeep : W / Real.tan φ ≤ H)
    (e : Equilibrium W (slitHeight W H φ) γ σ p τ (slitDensity W H φ t))
    (hroof : ∀ᵐ x ∂volume.restrict (Icc (-W) W), RoofTrace φ 0 x (t x)) :
    γ * W ^ 2 / Real.tan φ ≤ ∫ x in Icc (-W) W, p x := by
  have hH := (div_pos hW (tan_pos_of_mem_Ioo hφ)).trans_le hdeep
  obtain ⟨hc, ha⟩ := slit_deep_geometry hW hφ hdeep
  have h := theorem_1B_slit (c := 0) hW hH hφ e (by simpa [hc] using hroof)
  simpa [hc, ha, mul_div_assoc] using h

end GranularArching.Planar
