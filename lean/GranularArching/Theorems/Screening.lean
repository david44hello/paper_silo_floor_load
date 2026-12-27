-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Hopper
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.LiminfLimsup

/-!
# Theorem 3(2) — Apex screening with surcharge

The input `h3B` is the conclusion of `theorem_3_2_hopper_upper`, with `m = mHopMinus φ α δw`
and `μh = muHop α δw`. The outlet moment estimate `hM` has the form supplied by
`floor_moment_abs_le` on the outlet disk. Taking `μb = 0` covers a smooth outlet.

The estimates hold along arbitrary filters. A signed quantity can be unbounded below
even under an upper estimate. For these quantities we give the eventual inequalities
without further assumptions and make coboundedness explicit for the real limsup.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Asymptotics

namespace GranularArching

variable {ρ g α m μh : ℝ}

/-! ## Finite-height estimates -/

/-- The moment-corrected load dominates the weighted force even if the weight is negative. -/
lemma hopper_weighted_force_le {R1 μb F M : ℝ}
    (hR1 : 0 < R1) (hμh : 0 ≤ μh) (hM : |M| ≤ μb * R1 * F) :
    (1 - μh * μb) * F ≤ F - (μh / R1) * M := by
  calc
    (1 - μh * μb) * F = F - (μh / R1) * (μb * R1 * F) := by field_simp
    _ ≤ F - (μh / R1) * M := sub_le_sub_left
      (mul_le_mul_of_nonneg_left ((le_abs_self M).trans hM) (div_nonneg hμh hR1.le)) _

/-- Theorem 3(2), power-law upper bound at a subcritical frictional outlet. -/
theorem theorem_3_2_subcritical_hopper_upper {R0 R1 Q0 μb F M : ℝ}
    (hR1 : 0 < R1) (hμh : 0 ≤ μh) (hsub : μh * μb < 1)
    (hM : |M| ≤ μb * R1 * F)
    (h3B : F - (μh / R1) * M ≤ (R1 / R0) ^ m * Q0 +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) :
    F ≤ (1 - μh * μb)⁻¹ * ((R1 / R0) ^ m * Q0 +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) :=
  (le_inv_mul_iff₀ (sub_pos.mpr hsub)).2 ((hopper_weighted_force_le hR1 hμh hM).trans h3B)

/-- Subtract the transmitted surcharge before applying the strict cubic estimate. -/
lemma hopper_cubic_upper_with_surcharge {R0 R1 Q0 F M : ℝ}
    (hR1 : 0 < R1) (hR : R1 < R0) (hρg : 0 < ρ * g)
    (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (h3B : F - (μh / R1) * M ≤ (R1 / R0) ^ m * Q0 +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) :
    F - (μh / R1) * M < (R1 / R0) ^ m * Q0 +
      ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α) := by
  rw [add_comm, ← sub_lt_iff_lt_add, sub_right_comm]
  apply theorem_3_2_cubic_apex_screening hR1 hR hρg hα hm
  rw [sub_right_comm, sub_le_iff_le_add, add_comm]
  exact h3B

/-- Theorem 3(2), strict pure-load bound at finite height with zero surcharge. -/
theorem theorem_3_2_subcritical_cubic_apex_screening {R0 R1 μb F M : ℝ}
    (hR1 : 0 < R1) (hR : R1 < R0) (hρg : 0 < ρ * g)
    (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (hμh : 0 ≤ μh) (hsub : μh * μb < 1) (hM : |M| ≤ μb * R1 * F)
    (h3B : F - (μh / R1) * M ≤
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0)) :
    F < (1 - μh * μb)⁻¹ * (ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α)) :=
  (lt_inv_mul_iff₀ (sub_pos.mpr hsub)).2 <|
    (hopper_weighted_force_le hR1 hμh hM).trans_lt
      (theorem_3_2_cubic_apex_screening hR1 hR hρg hα hm h3B)

variable {ι : Type*} {l : Filter ι}

private lemma screening_limsup_le {X : ι → ℝ} {C : ℝ}
    (hcb : l.IsCoboundedUnder (· ≤ ·) X)
    (h : ∀ ε > 0, ∀ᶠ i in l, X i < C + ε) :
    limsup X l ≤ C := by
  have hb : l.IsBoundedUnder (· ≤ ·) X :=
    isBoundedUnder_of_eventually_le ((h 1 zero_lt_one).mono fun _ hi => hi.le)
  refine (limsup_le_iff hcb hb).2 fun y hy => ?_
  have he := h (y - C) (sub_pos.mpr hy)
  rwa [show C + (y - C) = y by ring] at he

private lemma screening_force_limsup_le [l.NeBot] {X W : ι → ℝ} {c C : ℝ}
    (hc : 0 < c) (hX : ∀ᶠ i in l, 0 ≤ X i)
    (hW : ∀ᶠ i in l, c * X i ≤ W i)
    (h : ∀ ε > 0, ∀ᶠ i in l, W i < C + ε) :
    limsup X l ≤ c⁻¹ * C := by
  apply screening_limsup_le (isCoboundedUnder_le_of_eventually_le l hX)
  intro ε hε
  filter_upwards [hW, h (c * ε) (mul_pos hc hε)] with i hi he
  apply (mul_lt_mul_iff_right₀ hc).mp
  rw [mul_add, mul_inv_cancel_left₀ hc.ne']
  exact hi.trans_lt he

/-! ## Fixed outlet, increasing fill -/

variable {R0 Q0 F M : ι → ℝ}

section FixedOutlet

variable {R1 : ℝ}

/-- Sufficient surcharge growth condition. Use `n = 0` for bounded total surcharge
or `n = 2` for a bound proportional to the top area (bounded top pressure). -/
lemma tendsto_hopper_surcharge_of_isBigO {n : ℕ}
    (hR1 : 0 < R1) (hR0 : Tendsto R0 l atTop) (hn : (n : ℝ) < m)
    (hQ : Q0 =O[l] (fun i => R0 i ^ n)) :
    Tendsto (fun i => (R1 / R0 i) ^ m * Q0 i) l (𝓝 0) := by
  apply ((isBigO_refl (fun i => (R1 / R0 i) ^ m) l).mul hQ).trans_tendsto
  have hp := (hR0.const_div_atTop R1).rpow_const_nhds_zero (sub_pos.mpr hn)
  have ht := hp.mul_const (R1 ^ n)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hR0.eventually (eventually_gt_atTop 0)] with i hi
  rw [Real.rpow_sub_natCast (div_pos hR1 hi).ne', div_pow]
  field_simp

variable (hR1 : 0 < R1) (hR0 : Tendsto R0 l atTop)
    (hρg : 0 < ρ * g) (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (h3B : ∀ᶠ i in l, F i - (μh / R1) * M i ≤ (R1 / R0 i) ^ m * Q0 i +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0 i))
    (hQ : Tendsto (fun i => (R1 / R0 i) ^ m * Q0 i) l (𝓝 0))

include hR1 hR0 hρg hα hm h3B hQ

/-- Theorem 3(2)(i), eventual upper estimate for the moment-corrected load. -/
theorem theorem_3_2_fixed_outlet_eventually :
    ∀ ε > 0, ∀ᶠ i in l, F i - (μh / R1) * M i <
      ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α) + ε := by
  intro ε hε
  filter_upwards [hR0.eventually (eventually_gt_atTop R1), h3B, hQ.eventually (gt_mem_nhds hε)]
    with i hR hi he
  rw [add_comm]
  exact (hopper_cubic_upper_with_surcharge hR1 hR hρg hα hm hi).trans
    (add_lt_add_left he _)

/-- Theorem 3(2)(i), real limsup for the moment-corrected load. -/
theorem theorem_3_2_fixed_outlet_limsup
    (hcb : l.IsCoboundedUnder (· ≤ ·) (fun i => F i - (μh / R1) * M i)) :
    limsup (fun i => F i - (μh / R1) * M i) l ≤
      ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α) :=
  screening_limsup_le hcb (theorem_3_2_fixed_outlet_eventually hR1 hR0 hρg hα hm h3B hQ)

/-- Theorem 3(2)(i), real limsup for the pure load at a smooth or subcritical outlet.
Compression supplies the lower bound for the real limsup. -/
theorem theorem_3_2_fixed_outlet_force_limsup [l.NeBot] {μb : ℝ}
    (hμh : 0 ≤ μh) (hsub : μh * μb < 1) (hF : ∀ᶠ i in l, 0 ≤ F i)
    (hM : ∀ᶠ i in l, |M i| ≤ μb * R1 * F i) :
    limsup F l ≤ (1 - μh * μb)⁻¹ * (ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α)) :=
  screening_force_limsup_le (sub_pos.mpr hsub) hF
    (hM.mono fun _ hi => hopper_weighted_force_le hR1 hμh hi)
    (theorem_3_2_fixed_outlet_eventually hR1 hR0 hρg hα hm h3B hQ)

end FixedOutlet

/-! ## Shrinking outlet, fixed angles -/

section ShrinkingOutlet

variable {R1 μb : ι → ℝ}
    (hR1 : Tendsto R1 l (𝓝[>] (0 : ℝ))) (hR : ∀ᶠ i in l, R1 i < R0 i)
    (hρg : 0 < ρ * g) (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (h3B : ∀ᶠ i in l, F i - (μh / R1 i) * M i ≤ (R1 i / R0 i) ^ m * Q0 i +
      (ρ * g * Real.pi * R1 i ^ 3 / Real.tan α) * Phi_m m (R1 i / R0 i))
    (hμh : 0 ≤ μh) (hM : ∀ᶠ i in l, |M i| ≤ μb i * R1 i * F i)

include hR1 hR hρg hα hm h3B hμh hM

private lemma shrinking_weighted_cubic_upper :
    ∀ᶠ i in l, (1 - μh * μb i) * F i < (R1 i / R0 i) ^ m * Q0 i +
      (ρ * g * Real.pi / ((m - 3) * Real.tan α)) * R1 i ^ 3 := by
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hR1, hR, h3B, hM] with i hp hr hi hmi
  have hpos : 0 < R1 i := hp
  rw [div_mul_eq_mul_div]
  exact (hopper_weighted_force_le hpos hμh hmi).trans_lt
    (hopper_cubic_upper_with_surcharge hpos hr hρg hα hm hi)

section LittleO

variable (hQ : (fun i => (R1 i / R0 i) ^ m * Q0 i) =o[l] (fun i => R1 i ^ 3))

include hQ

/-- Theorem 3(2)(ii), weighted estimate with variable outlet friction. Neither a
positive margin nor convergence of the radius ratio to zero is required. -/
theorem theorem_3_2_shrinking_outlet_weighted_eventually :
    ∀ ε > 0, ∀ᶠ i in l, (1 - μh * μb i) * (F i / R1 i ^ 3) <
      ρ * g * Real.pi / ((m - 3) * Real.tan α) + ε := by
  intro ε hε
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hR1,
    shrinking_weighted_cubic_upper hR1 hR hρg hα hm h3B hμh hM,
    hQ.tendsto_div_nhds_zero.eventually (gt_mem_nhds hε)] with i hp hi he
  have hc : 0 < R1 i ^ 3 := pow_pos (show 0 < R1 i from hp) 3
  rw [← mul_div_assoc, div_lt_iff₀ hc, add_comm, add_mul]
  exact hi.trans (add_lt_add_left ((div_lt_iff₀ hc).mp he) _)

/-- Theorem 3(2)(ii), real limsup for the weighted force per cubic outlet radius. -/
theorem theorem_3_2_shrinking_outlet_weighted_limsup
    (hcb : l.IsCoboundedUnder (· ≤ ·) (fun i => (1 - μh * μb i) * (F i / R1 i ^ 3))) :
    limsup (fun i => (1 - μh * μb i) * (F i / R1 i ^ 3)) l ≤
      ρ * g * Real.pi / ((m - 3) * Real.tan α) :=
  screening_limsup_le hcb
    (theorem_3_2_shrinking_outlet_weighted_eventually hR1 hR hρg hα hm h3B hμh hM hQ)

/-- Theorem 3(2)(ii), a uniform positive margin gives a pure-load limsup.
The nonnegative load allows decreasing the weight to `c₀`. -/
theorem theorem_3_2_shrinking_outlet_force_limsup [l.NeBot] {c₀ : ℝ}
    (hc : 0 < c₀) (hmargin : ∀ᶠ i in l, c₀ ≤ 1 - μh * μb i)
    (hF : ∀ᶠ i in l, 0 ≤ F i) :
    limsup (fun i => F i / R1 i ^ 3) l ≤ c₀⁻¹ * (ρ * g * Real.pi / ((m - 3) * Real.tan α)) := by
  have hnn : ∀ᶠ i in l, 0 ≤ F i / R1 i ^ 3 := by
    filter_upwards [eventually_mem_of_tendsto_nhdsWithin hR1, hF] with i hp hf
    exact div_nonneg hf (pow_pos (show 0 < R1 i from hp) 3).le
  refine screening_force_limsup_le hc hnn ?_
    (theorem_3_2_shrinking_outlet_weighted_eventually hR1 hR hρg hα hm h3B hμh hM hQ)
  filter_upwards [hmargin, hnn] with i hi hn
  exact mul_le_mul_of_nonneg_right hi hn

end LittleO

/-- Theorem 3(2)(ii), the big-O variant under the same uniform subcritical margin. -/
theorem theorem_3_2_shrinking_outlet_force_isBigO {c₀ : ℝ}
    (hQ : (fun i => (R1 i / R0 i) ^ m * Q0 i) =O[l] (fun i => R1 i ^ 3))
    (hc : 0 < c₀) (hmargin : ∀ᶠ i in l, c₀ ≤ 1 - μh * μb i)
    (hF : ∀ᶠ i in l, 0 ≤ F i) :
    F =O[l] (fun i => R1 i ^ 3) := by
  obtain ⟨K, hK⟩ := isBigO_iff.mp hQ
  apply IsBigO.of_bound (c₀⁻¹ * (K + ρ * g * Real.pi / ((m - 3) * Real.tan α)))
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hR1, hF, hmargin, hK,
    shrinking_weighted_cubic_upper hR1 hR hρg hα hm h3B hμh hM] with i hp hf hmarg hk hi
  have hpos : 0 < R1 i ^ 3 := pow_pos (show 0 < R1 i from hp) 3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hk
  rw [Real.norm_eq_abs, abs_of_nonneg hf, Real.norm_eq_abs, abs_of_pos hpos,
    mul_assoc, le_inv_mul_iff₀ hc, add_mul]
  exact (mul_le_mul_of_nonneg_right hmarg hf).trans
    (hi.le.trans (add_le_add_left ((le_abs_self _).trans hk) _))

end ShrinkingOutlet

end GranularArching
