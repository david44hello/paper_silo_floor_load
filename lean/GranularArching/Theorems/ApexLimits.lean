-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Screening
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Signed limsups for the two screening regimes -/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {ι : Type*} {l : Filter ι} {F M R0 Q0 : ι → ℝ}
    {μh ρ g m α : ℝ}

/-- Transform an eventual upper estimate into an extended-real limsup.
This does not need a lower bound on the signed quantity. -/
theorem upper_limsup {f : ι → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in l, f i < c + ε) :
    limsup (fun i => (f i : EReal)) l ≤ (c : EReal) := by
  have hl : Tendsto (fun ε : ℝ => c + ε) (𝓝[>] 0) (𝓝 c) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := c)).add hi
  apply ge_of_tendsto (EReal.tendsto_coe.mpr hl)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact limsup_le_of_le (h := (h ε hε).mono fun _ hx => EReal.coe_le_coe hx.le)

/-- Theorem 3(2)(i), without a coboundedness assumption on the load minus moment. -/
theorem fixed_outlet_signed_limsup {R1 : ℝ}
    (hR1 : 0 < R1) (hR0 : Tendsto R0 l atTop)
    (hρg : 0 < ρ * g) (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (h3B : ∀ᶠ i in l, F i - (μh / R1) * M i ≤ (R1 / R0 i) ^ m * Q0 i +
      (ρ * g * Real.pi * R1 ^ 3 / Real.tan α) * Phi_m m (R1 / R0 i))
    (hQ : Tendsto (fun i => (R1 / R0 i) ^ m * Q0 i) l (𝓝 0)) :
    limsup (fun i => ((F i - (μh / R1) * M i : ℝ) : EReal)) l ≤
      ((ρ * g * Real.pi * R1 ^ 3 / ((m - 3) * Real.tan α) : ℝ) : EReal) :=
  upper_limsup (theorem_3_2_fixed_outlet_eventually hR1 hR0 hρg hα hm h3B hQ)

/-- Theorem 3(2)(ii), without a coboundedness assumption on the weighted force. -/
theorem shrinking_outlet_signed_limsup {R1 μb : ι → ℝ}
    (hR1 : Tendsto R1 l (𝓝[>] (0 : ℝ))) (hR : ∀ᶠ i in l, R1 i < R0 i)
    (hρg : 0 < ρ * g) (hα : 0 < α ∧ α < Real.pi / 2) (hm : 3 < m)
    (h3B : ∀ᶠ i in l, F i - (μh / R1 i) * M i ≤ (R1 i / R0 i) ^ m * Q0 i +
      (ρ * g * Real.pi * R1 i ^ 3 / Real.tan α) * Phi_m m (R1 i / R0 i))
    (hμh : 0 ≤ μh) (hM : ∀ᶠ i in l, |M i| ≤ μb i * R1 i * F i)
    (hQ : (fun i => (R1 i / R0 i) ^ m * Q0 i) =o[l] (fun i => R1 i ^ 3)) :
    limsup (fun i => (((1 - μh * μb i) * (F i / R1 i ^ 3) : ℝ) : EReal)) l ≤
      ((ρ * g * Real.pi / ((m - 3) * Real.tan α) : ℝ) : EReal) :=
  upper_limsup (theorem_3_2_shrinking_outlet_weighted_eventually hR1 hR hρg hα hm h3B hμh hM hQ)

end GranularArching
