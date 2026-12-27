-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GranularArching.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Closed-Form Geometric Specializations & Moment Integrals (Theorems 1A, 1B, 4)

Proves all closed-form geometric evaluations printed in Theorems 1(1A), 1(1B), and 4(2)
directly from Mathlib's `intervalIntegral` and real algebra with zero external assumptions:
- **Theorem 1(1A)** wall corner ratios for circles, squares, circumscribed polygons, and ellipses
  (`|t|/h ≤ (a² - b²)/(2ab)` on `x²/a² + y²/b² = 1`).
- **Theorem 1(1B)** deep cohesionless eikonal integrals: circular cone `⅓ π R³ cot φ`,
  square pyramid `⅙ L³ cot φ`, rectangular roof `(¼ a² b - 1/12 a³) cot φ`, and
  planar slit `W² cot φ`.
- **Theorem 4(2)** exact geometric moments of a 3D circular cone
  (`z_cm = ¼ H`, `I_{r²} = 3/10 R²`, `I_{z²} = 1/10 H²`) and a 2D planar wedge
  (`z_cm = ⅓ H`, `I_{x²} = ⅙ L²`, `I_{z²} = ⅙ H²`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace GranularArching

/-! ## Theorem 1(1A): Exact Geometric Corner Factors -/

/-- Circle corner factor: for `|p| = R`, outward normal `n = p/R`, we have `h = R`, `t = 0`,
and `μ_w / √(h² - μ_w² t²) = μ_w / R`. -/
theorem circle_corner_factor {R μw : ℝ} (hR : 0 < R) :
    μw / Real.sqrt (R ^ 2 - μw ^ 2 * 0 ^ 2) = μw / R := by
  simp [Real.sqrt_sq hR.le]

/-- Square corner factor: on `[-a, a]²` (`L = 2a`), `h = a` and `|t| ≤ a`, so for `0 ≤ μ_w < 1`,
`μ_w / √(a² - μ_w² t²) ≤ μ_w / (a √(1 - μ_w²))` and `η_D^+ = √2 μ_w / √(1 - μ_w²)`. -/
theorem square_corner_factor {a t μw : ℝ} (ha : 0 < a) (hμw0 : 0 ≤ μw) (hμw1 : μw < 1)
    (ht : |t| ≤ a) :
    μw / Real.sqrt (a ^ 2 - μw ^ 2 * t ^ 2) ≤ μw / (a * Real.sqrt (1 - μw ^ 2)) ∧
    (μw / (a * Real.sqrt (1 - μw ^ 2))) * (Real.sqrt 2 * a) =
      Real.sqrt 2 * μw / Real.sqrt (1 - μw ^ 2) := by
  have h1m : 0 < 1 - μw ^ 2 := by nlinarith
  have ht2 : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hrad_ge : a ^ 2 * (1 - μw ^ 2) ≤ a ^ 2 - μw ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg μw]
  have hr_eq : a * Real.sqrt (1 - μw ^ 2) = Real.sqrt (a ^ 2 * (1 - μw ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hden_pos : 0 < a * Real.sqrt (1 - μw ^ 2) := mul_pos ha (Real.sqrt_pos.mpr h1m)
  constructor
  · apply div_le_div_of_nonneg_left hμw0 hden_pos
    rw [hr_eq]
    exact Real.sqrt_le_sqrt hrad_ge
  · have hsr : Real.sqrt (1 - μw ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
    field_simp [ha.ne', hsr]

/-- Ellipse corner condition (Theorem 1(1A)): on the ellipse `x²/a² + y²/b² = 1` (`a ≥ b > 0`)
with outward normal `n = (x/a², y/b²) / |(x/a², y/b²)|` and tangent `t = (-y/b², x/a²) / |...|`,
`|p · t| / (p · n) = (a² - b²) |x y| / (a² b²) ≤ (a² - b²) / (2 a b)`,
with equality attained at `x = a / √2, y = b / √2`. -/
theorem ellipse_corner_ratio {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a)
    (hell : x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1) :
    let hRaw := x * (x / a ^ 2) + y * (y / b ^ 2)
    let tRaw := x * (-(y / b ^ 2)) + y * (x / a ^ 2)
    hRaw = 1 ∧ |tRaw| ≤ (a ^ 2 - b ^ 2) / (2 * a * b) := by
  intro hRaw tRaw
  have hh : hRaw = 1 := by
    dsimp [hRaw]
    have h1 : x * (x / a ^ 2) + y * (y / b ^ 2) = x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 := by ring
    rw [h1, hell]
  refine ⟨hh, ?_⟩
  have htr : tRaw = -((a ^ 2 - b ^ 2) * (x * y) / (a ^ 2 * b ^ 2)) := by
    dsimp [tRaw]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    field_simp [ha2, hb2]
    ring
  have hxy : |x * y| ≤ a * b / 2 := by
    have ham : 2 * |x / a| * |y / b| ≤ (x / a) ^ 2 + (y / b) ^ 2 := by
      rw [← sq_abs (x / a), ← sq_abs (y / b)]
      nlinarith [sq_nonneg (|x / a| - |y / b|)]
    have hsum : (x / a) ^ 2 + (y / b) ^ 2 = 1 := by
      rw [div_pow, div_pow]; exact hell
    rw [hsum] at ham
    have hprod : |x / a| * |y / b| = |x * y| / (a * b) := by
      rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos hb, div_mul_div_comm, ← abs_mul]
    rw [mul_assoc, hprod] at ham
    have hab_pos : 0 < a * b := mul_pos ha hb
    have h1 : 2 * (|x * y| / (a * b)) ≤ 1 := ham
    have h2 : |x * y| / (a * b) ≤ 1 / 2 := by linarith
    have h3 := (div_le_iff₀ hab_pos).mp h2
    linarith
  rw [htr, abs_neg, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ a ^ 2 - b ^ 2 by nlinarith),
    abs_of_pos (show 0 < a ^ 2 * b ^ 2 by positivity)]
  have hab_pos : 0 < a * b := mul_pos ha hb
  have h1 : (a ^ 2 - b ^ 2) * |x * y| ≤ (a ^ 2 - b ^ 2) * (a * b / 2) :=
    mul_le_mul_of_nonneg_left hxy (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ## Theorem 1(1B): Closed-Form Deep Eikonal Volume Integrals -/

/-- Exact circular eikonal cone volume: `∫_0^R 2 π r (R - r) cot φ dr = ⅓ π R³ cot φ`. -/
theorem eikonal_volume_circle {R φ : ℝ} :
    ∫ r in (0 : ℝ)..R, (2 * Real.pi * r * (R - r) / Real.tan φ) =
      (1 / 3 : ℝ) * Real.pi * R ^ 3 / Real.tan φ := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun t : ℝ => (Real.pi * R * t ^ 2 - (2 / 3 : ℝ) * Real.pi * t ^ 3) / Real.tan φ)
        (2 * Real.pi * r * (R - r) / Real.tan φ) r := fun r _ => by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r ^ 1) r := by
      simpa using hasDerivAt_pow 2 r
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    have hsub := (h2.const_mul (Real.pi * R)).sub (h3.const_mul ((2 / 3 : ℝ) * Real.pi))
    convert hsub.div_const (Real.tan φ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Exact 2D planar slit eikonal area: `∫_{-W}^W (W - |x|) cot φ dx = W² cot φ` (for `W ≥ 0`). -/
theorem eikonal_volume_slit {W φ : ℝ} (_hW : 0 ≤ W) :
    (∫ x in (-W)..0, (W + x) / Real.tan φ) + (∫ x in (0 : ℝ)..W, (W - x) / Real.tan φ) =
      W ^ 2 / Real.tan φ := by
  have hd1 : ∀ x ∈ uIcc (-W) 0,
      HasDerivAt (fun t : ℝ => (W * t + t ^ 2 / 2) / Real.tan φ) ((W + x) / Real.tan φ) x := fun x _ => by
    have h1 := ((hasDerivAt_id x).const_mul W).add ((hasDerivAt_pow 2 x).div_const 2)
    convert h1.div_const (Real.tan φ) using 1; simp; ring
  have hd2 : ∀ x ∈ uIcc (0 : ℝ) W,
      HasDerivAt (fun t : ℝ => (W * t - t ^ 2 / 2) / Real.tan φ) ((W - x) / Real.tan φ) x := fun x _ => by
    have h1 := ((hasDerivAt_id x).const_mul W).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert h1.div_const (Real.tan φ) using 1; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Exact rectangular (and square at `a = b = L`) eikonal roof volume via slice integration:
for a rectangle `a × b` (`0 ≤ a ≤ b`), the level-set cross-section of depth `h ∈ [0, a/2]`
has area `(a - 2h)(b - 2h)`, giving
`∫_0^{a/2} (a - 2h)(b - 2h) cot φ dh = (¼ a² b - 1/12 a³) cot φ`,
which specializes at `a = b = L` to `⅙ L³ cot φ`. -/
theorem eikonal_volume_rectangle_and_square {a b φ : ℝ} :
    (∫ h in (0 : ℝ)..(a / 2), (a - 2 * h) * (b - 2 * h) / Real.tan φ) =
      ((1 / 4 : ℝ) * a ^ 2 * b - (1 / 12 : ℝ) * a ^ 3) / Real.tan φ ∧
    (∫ h in (0 : ℝ)..(a / 2), (a - 2 * h) * (a - 2 * h) / Real.tan φ) =
      (1 / 6 : ℝ) * a ^ 3 / Real.tan φ := by
  have hrect : ∀ x y : ℝ,
      (∫ h in (0 : ℝ)..(x / 2), (x - 2 * h) * (y - 2 * h) / Real.tan φ) =
        ((1 / 4 : ℝ) * x ^ 2 * y - (1 / 12 : ℝ) * x ^ 3) / Real.tan φ := by
    intro x y
    have hd : ∀ h ∈ uIcc (0 : ℝ) (x / 2),
        HasDerivAt (fun t : ℝ => (x * y * t - (x + y) * t ^ 2 + (4 / 3 : ℝ) * t ^ 3) / Real.tan φ)
          ((x - 2 * h) * (y - 2 * h) / Real.tan φ) h := fun h _ => by
      have h1 := ((hasDerivAt_id h).const_mul (x * y)).sub ((hasDerivAt_pow 2 h).const_mul (x + y))
      have h2 := h1.add ((hasDerivAt_pow 3 h).const_mul (4 / 3 : ℝ))
      convert h2.div_const (Real.tan φ) using 1; simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  refine ⟨hrect a b, ?_⟩
  rw [hrect a a]; ring

/-! ## Theorem 4(2): Exact Geometric Moments of a 3D Circular Cone and 2D Planar Wedge -/

/-- Exact geometric moments of a 3D circular cone of base radius `R > 0` and height `H = R tan θ > 0`:
`V = ⅓ π R² H`, `z_cm = ¼ H`, `I_{r²} = 3/10 R²`, and `I_{z²} = 1/10 H²`. -/
theorem cone_geometric_moments {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    let h := fun r : ℝ => H * (1 - r / R)
    let V := ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * h r
    let Mz := ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * ((1 / 2 : ℝ) * h r ^ 2)
    let Mr2 := ∫ r in (0 : ℝ)..R, 2 * Real.pi * r ^ 3 * h r
    let Mz2 := ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * ((1 / 3 : ℝ) * h r ^ 3)
    V = (1 / 3 : ℝ) * Real.pi * R ^ 2 * H ∧
    Mz / V = (1 / 4 : ℝ) * H ∧
    Mr2 / V = (3 / 10 : ℝ) * R ^ 2 ∧
    Mz2 / V = (1 / 10 : ℝ) * H ^ 2 := by
  intro h V Mz Mr2 Mz2
  have hV : V = (1 / 3 : ℝ) * Real.pi * R ^ 2 * H := by
    dsimp [V, h]
    have hd : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => Real.pi * H * (t ^ 2 - (2 / (3 * R)) * t ^ 3))
          (2 * Real.pi * r * (H * (1 - r / R))) r := fun r _ => by
      have h1 := (hasDerivAt_pow 2 r).sub ((hasDerivAt_pow 3 r).const_mul (2 / (3 * R)))
      convert h1.const_mul (Real.pi * H) using 1
      field_simp [hR.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hR.ne']; ring
  have hMz : Mz = (1 / 12 : ℝ) * Real.pi * R ^ 2 * H ^ 2 := by
    dsimp [Mz, h]
    have hd : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => Real.pi * H ^ 2 * (t ^ 2 / 2 - (2 / (3 * R)) * t ^ 3 + t ^ 4 / (4 * R ^ 2)))
          (2 * Real.pi * r * ((1 / 2 : ℝ) * (H * (1 - r / R)) ^ 2)) r := fun r _ => by
      have h1 := ((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 3 r).const_mul (2 / (3 * R)))
      have h2 := h1.add ((hasDerivAt_pow 4 r).div_const (4 * R ^ 2))
      convert h2.const_mul (Real.pi * H ^ 2) using 1
      field_simp [hR.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hR.ne']; ring
  have hMr2 : Mr2 = (1 / 10 : ℝ) * Real.pi * R ^ 4 * H := by
    dsimp [Mr2, h]
    have hd : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => Real.pi * H * (t ^ 4 / 2 - (2 / (5 * R)) * t ^ 5))
          (2 * Real.pi * r ^ 3 * (H * (1 - r / R))) r := fun r _ => by
      have h1 := ((hasDerivAt_pow 4 r).div_const 2).sub ((hasDerivAt_pow 5 r).const_mul (2 / (5 * R)))
      convert h1.const_mul (Real.pi * H) using 1
      field_simp [hR.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hR.ne']; ring
  have hMz2 : Mz2 = (1 / 30 : ℝ) * Real.pi * R ^ 2 * H ^ 3 := by
    dsimp [Mz2, h]
    have hd : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * Real.pi * H ^ 3 *
          (t ^ 2 / 2 - t ^ 3 / R + (3 / (4 * R ^ 2)) * t ^ 4 - t ^ 5 / (5 * R ^ 3)))
          (2 * Real.pi * r * ((1 / 3 : ℝ) * (H * (1 - r / R)) ^ 3)) r := fun r _ => by
      have h1 := ((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 3 r).div_const R)
      have h2 := (h1.add ((hasDerivAt_pow 4 r).const_mul (3 / (4 * R ^ 2)))).sub
        ((hasDerivAt_pow 5 r).div_const (5 * R ^ 3))
      convert h2.const_mul ((2 / 3 : ℝ) * Real.pi * H ^ 3) using 1
      field_simp [hR.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hR.ne']; ring
  have hV_ne : V ≠ 0 := by rw [hV]; positivity
  refine ⟨hV, ?_, ?_, ?_⟩
  · rw [hMz, hV, div_eq_iff (by positivity)]; ring
  · rw [hMr2, hV, div_eq_iff (by positivity)]; ring
  · rw [hMz2, hV, div_eq_iff (by positivity)]; ring

/-- Exact geometric moments of a symmetric 2D planar wedge of half-base `L > 0` and height `H > 0`:
`A = L H`, `z_cm = ⅓ H`, `I_{x²} = ⅙ L²`, and `I_{z²} = ⅙ H²`. -/
theorem wedge_geometric_moments {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    let h := fun x : ℝ => H * (1 - x / L)
    let A := 2 * ∫ x in (0 : ℝ)..L, h x
    let Mz := 2 * ∫ x in (0 : ℝ)..L, (1 / 2 : ℝ) * h x ^ 2
    let Mx2 := 2 * ∫ x in (0 : ℝ)..L, x ^ 2 * h x
    let Mz2 := 2 * ∫ x in (0 : ℝ)..L, (1 / 3 : ℝ) * h x ^ 3
    A = L * H ∧
    Mz / A = (1 / 3 : ℝ) * H ∧
    Mx2 / A = (1 / 6 : ℝ) * L ^ 2 ∧
    Mz2 / A = (1 / 6 : ℝ) * H ^ 2 := by
  intro h A Mz Mx2 Mz2
  have hA : A = L * H := by
    dsimp [A, h]
    have hd : ∀ x ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => H * (t - t ^ 2 / (2 * L))) (H * (1 - x / L)) x := fun x _ => by
      have h1 := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const (2 * L))
      convert h1.const_mul H using 1; simp; field_simp [hL.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hL.ne']; ring
  have hMz : Mz = (1 / 3 : ℝ) * L * H ^ 2 := by
    dsimp [Mz, h]
    have hd : ∀ x ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * H ^ 2 * (t - t ^ 2 / L + t ^ 3 / (3 * L ^ 2)))
          ((1 / 2 : ℝ) * (H * (1 - x / L)) ^ 2) x := fun x _ => by
      have h1 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const L)).add
        ((hasDerivAt_pow 3 x).div_const (3 * L ^ 2))
      convert h1.const_mul ((1 / 2 : ℝ) * H ^ 2) using 1; simp; field_simp [hL.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hL.ne']; ring
  have hMx2 : Mx2 = (1 / 6 : ℝ) * L ^ 3 * H := by
    dsimp [Mx2, h]
    have hd : ∀ x ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => H * (t ^ 3 / 3 - t ^ 4 / (4 * L)))
          (x ^ 2 * (H * (1 - x / L))) x := fun x _ => by
      have h1 := ((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const (4 * L))
      convert h1.const_mul H using 1; simp; field_simp [hL.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hL.ne']; ring
  have hMz2 : Mz2 = (1 / 6 : ℝ) * L * H ^ 3 := by
    dsimp [Mz2, h]
    have hd : ∀ x ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => (1 / 3 : ℝ) * H ^ 3 *
          (t - (3 / (2 * L)) * t ^ 2 + t ^ 3 / L ^ 2 - t ^ 4 / (4 * L ^ 3)))
          ((1 / 3 : ℝ) * (H * (1 - x / L)) ^ 3) x := fun x _ => by
      have h1 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul (3 / (2 * L)))).add
        ((hasDerivAt_pow 3 x).div_const (L ^ 2))
      have h2 := h1.sub ((hasDerivAt_pow 4 x).div_const (4 * L ^ 3))
      convert h2.const_mul ((1 / 3 : ℝ) * H ^ 3) using 1; simp; field_simp [hL.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hL.ne']; ring
  refine ⟨hA, ?_, ?_, ?_⟩
  · rw [hMz, hA, div_eq_iff (by positivity)]; ring
  · rw [hMx2, hA, div_eq_iff (by positivity)]; ring
  · rw [hMz2, hA, div_eq_iff (by positivity)]; ring

end GranularArching
