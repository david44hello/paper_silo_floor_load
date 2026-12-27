-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.SharedFace

/-!
# Normal traces across a finite partition

A finite volume partition may introduce internal interfaces. Summing
the scalar Green formulas cancels their total flux in the weak sense.
Uniqueness on the union of the surfaces then gives pointwise agreement
almost everywhere on each exterior part with a unique adjacent piece.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {r : ℕ} {Ω : Set Vec3} {P : Fin r → Set Vec3}
    {σ : Vec3 → Mat3} {t b : Vec3 → Vec3} {T : Fin r → Vec3 → Vec3}

private lemma area_finite (h : HDivTraction Ω σ b t) : euclideanArea (frontier Ω) < ⊤ := by
  simpa [boundaryArea] using h.area.measure_univ_lt_top

private lemma trace_sum_pairing (h : HDivTraction Ω σ b t)
    (hp : ∀ j, HDivTraction (P j) σ b (T j))
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j))
    {u : Vec3 → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin 3) :
    (∫ x, u x * t x i ∂boundaryArea Ω) =
      ∑ j, ∫ x, u x * T j x i ∂boundaryArea (P j) := by
  have hb := (h.body rfl).volume_mul hu.continuous ((h.body rfl).force i)
  have hg : IntegrableOn (fun x => dotProduct (levelGrad u x) (σ x i)) Ω volume :=
    integrable_finsetSum Finset.univ fun k _ =>
      (h.body rfl).volume_mul ((hu.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := (Pi.single k 1 : Vec3)))) ((h.body rfl).stress i k)
  unfold IntegrableOn at hb hg
  rw [hv] at hb hg
  rw [← h.pairing univ isOpen_univ (subset_univ _) u hu.contDiffOn i, hv,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp hb),
    integral_finsetSum_measure (integrable_finsetSum_measure.mp hg), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (hp j).pairing univ isOpen_univ (subset_univ _) u hu.contDiffOn i

private def surfaceEntry (A : Set Vec3) (v : Vec3 → Vec3) (i : Fin 3) :=
  (frontier A).indicator (fun x => v x i)

private lemma surfaceEntry_int (h : HDivTraction Ω σ b t) {K : Set Vec3} (hk : frontier Ω ⊆ K)
    (i : Fin 3) {u : Vec3 → ℝ} (hu : Continuous u) :
    Integrable (fun x => u x * surfaceEntry Ω t i x) (euclideanArea.restrict K) ∧
    (∫ x in K, u x * surfaceEntry Ω t i x ∂euclideanArea) =
      ∫ x, u x * t x i ∂boundaryArea Ω := by
  have he : (fun x => u x * surfaceEntry Ω t i x) =
      (frontier Ω).indicator (fun x => u x * t x i) := by
    ext x
    by_cases hx : x ∈ frontier Ω <;> simp [surfaceEntry,hx]
  rw [he, integrable_indicator_iff isClosed_frontier.measurableSet,
    integral_indicator isClosed_frontier.measurableSet, IntegrableOn,
    Measure.restrict_restrict_of_subset hk]
  exact ⟨(h.body rfl).boundary_mul hu (h.trace i),rfl⟩

private theorem test_identify {μ : Measure Vec3} [IsFiniteMeasure μ] {f g : Vec3 → ℝ}
    (ht : ∀ u : Vec3 → ℝ, ContDiff ℝ 1 u →
      Integrable (fun x => u x * f x) μ ∧ Integrable (fun x => u x * g x) μ ∧
      (∫ x, u x * f x ∂μ) = ∫ x, u x * g x ∂μ) : f =ᵐ[μ] g := by
  have hf := ht (fun _ => 1) contDiff_const
  simp only [one_mul] at hf
  have hfg : ∀ᵐ x ∂μ, 0 ≤ f x - g x := by
    apply trace_ae_nonneg (hf.1.sub hf.2.1)
    intro u hu _
    obtain ⟨h1,h2,he⟩ := ht u hu
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub h1 h2, he, sub_self]
  have hgf : ∀ᵐ x ∂μ, 0 ≤ g x - f x := by
    apply trace_ae_nonneg (hf.2.1.sub hf.1)
    intro u hu _
    obtain ⟨h1,h2,he⟩ := ht u hu
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub h2 h1, he, sub_self]
  filter_upwards [hfg,hgf] with x h1 h2 using le_antisymm (sub_nonneg.mp h2) (sub_nonneg.mp h1)

/-- On the exterior boundary the total traction equals the sum of all
adjacent tractions. No cancellation on an internal interface is assumed. -/
theorem HDivTraction.partition (h : HDivTraction Ω σ b t)
    (hp : ∀ j, HDivTraction (P j) σ b (T j))
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j)) :
    ∀ᵐ x ∂boundaryArea Ω, t x = ∑ j, (frontier (P j)).indicator (T j) x := by
  let K := frontier Ω ∪ ⋃ j, frontier (P j)
  have hK : frontier Ω ⊆ K := subset_union_left
  have hKj (j : Fin r) : frontier (P j) ⊆ K :=
    (subset_iUnion (fun j => frontier (P j)) j).trans subset_union_right
  have : IsFiniteMeasure (euclideanArea.restrict K) := by
    constructor
    rw [Measure.restrict_apply_univ]
    apply measure_union_lt_top (area_finite h)
    simpa using (measure_biUnion_lt_top (μ := euclideanArea)
      (f := fun j => frontier (P j)) (finite_univ (α := Fin r)) (fun j _ => area_finite (hp j)))
  have hall : ∀ᵐ x ∂euclideanArea.restrict K, ∀ i,
      surfaceEntry Ω t i x = ∑ j, surfaceEntry (P j) (T j) i x := by
    apply ae_all_iff.mpr
    intro i
    apply test_identify
    intro u hu
    have ha := surfaceEntry_int h hK i hu.continuous
    have hj (j : Fin r) := surfaceEntry_int (hp j) (hKj j) i hu.continuous
    simp only [Finset.mul_sum]
    refine ⟨ha.1,integrable_finsetSum _ (fun j _ => (hj j).1),?_⟩
    rw [ha.2,trace_sum_pairing h hp hv hu,integral_finsetSum _ (fun j _ => (hj j).1)]
    exact Finset.sum_congr rfl fun j _ => (hj j).2.symm
  filter_upwards [boundaryArea_supported Ω,ae_restrict_of_ae_restrict_of_subset hK hall] with x hx hh
  ext i
  rw [Finset.sum_apply]
  have h' := hh i
  rw [surfaceEntry, indicator_of_mem hx] at h'
  refine h'.trans (Finset.sum_congr rfl ?_)
  intro j _
  by_cases hj : x ∈ frontier (P j) <;> simp [surfaceEntry,hj]


/-- A.e. changes of the interior representatives do not change the weak normal. -/
theorem HDivTraction.replace_interior {σ' : Vec3 → Mat3} {b' : Vec3 → Vec3}
    (h : HDivTraction Ω σ b t) (hs : σ =ᵐ[volume.restrict Ω] σ')
    (hd : b =ᵐ[volume.restrict Ω] b') : HDivTraction Ω σ' b' t := by
  refine ⟨h.openSet,h.bounded,h.area,?_,?_,h.trace,?_⟩
  · intro i j
    refine (h.stress i j).ae_eq ?_
    filter_upwards [hs] with x hx using congrArg (fun A : Mat3 => A i j) hx
  · intro i
    refine (h.force i).ae_eq ?_
    filter_upwards [hd] with x hx using congrFun hx i
  intro U ho hu f hf i
  rw [← h.pairing U ho hu f hf i]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hd] with x hx; simp only [hx]
  · apply integral_congr_ae
    filter_upwards [hs] with x hx; simp only [hx]

private theorem select_side (h : HDivTraction Ω σ b t)
    (hp : ∀ j, HDivTraction (P j) σ b (T j))
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j)) :
    ∀ᵐ x ∂boundaryArea Ω, ∀ j, x ∈ frontier (P j) →
      (∀ k, x ∈ frontier (P k) → k = j) → t x = T j x := by
  filter_upwards [h.partition hp hv] with x hx
  intro j hj huniq
  rw [hx,Finset.sum_eq_single j,indicator_of_mem hj]
  · intro k _ hne
    exact indicator_of_notMem (fun hh => hne (huniq k hh)) _
  · simp

private lemma identity_stress {n : Vec3 → Vec3} (hg : FluxGeometry Ω n) :
    HDivTraction Ω (fun _ => 1) (fun _ => 0) n := by
  have h := hg.smooth (σ := fun _ => 1) isOpen_univ (subset_univ _)
    (fun _ _ => contDiffOn_const)
  have he : rowDiv (fun _ => 1) = fun _ => (0 : Vec3) := by
    ext x i; simp [rowDiv,gradVec_const]
  simpa only [he,Matrix.one_mulVec] using h

/-- A finite piecewise C¹ stress. The pieces can meet one another in the
interior. On the exterior portion under consideration there is a unique
adjacent piece a.e. The normals are identified using the identity stress,
not by assuming agreement of the stress traces. -/
theorem piecewise_flux_limit
    {N : Vec3 → Vec3} {n : Fin r → Vec3 → Vec3} {F : Fin r → Vec3 → Mat3}
    {U : Fin r → Set Vec3}
    (h : HDivTraction Ω σ b t) (hg : FluxGeometry Ω N)
    (hp : ∀ j, FluxGeometry (P j) (n j))
    (hsub : ∀ j, P j ⊆ Ω)
    (hv : volume.restrict Ω = ∑ j, volume.restrict (P j))
    (hu : ∀ j, IsOpen (U j)) (hcl : ∀ j, closure (P j) ⊆ U j)
    (hf : ∀ j i k, ContDiffOn ℝ 1 (fun x => F j x i k) (U j))
    (hs : ∀ j, F j =ᵐ[volume.restrict (P j)] σ)
    (hd : ∀ j, rowDiv (F j) =ᵐ[volume.restrict (P j)] b) :
    ∀ᵐ x ∂boundaryArea Ω, (∃! j, x ∈ frontier (P j)) → OneSidedFlux Ω σ x (N x) (t x) := by
  have hpieces (j : Fin r) := ((hp j).smooth (hu j) (hcl j) (hf j)).replace_interior (hs j) (hd j)
  have hnormal := select_side (identity_stress hg) (fun j => identity_stress (hp j)) hv
  filter_upwards [select_side h hpieces hv,hnormal] with x ht hn
  rintro ⟨j,hj,honly⟩
  rw [ht j hj honly, hn j hj honly]
  refine ⟨P j,(hp j).openSet,hsub j,hj.1,?_⟩
  have hc : ContinuousAt (fun y => (F j y).mulVec (n j x)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply ContinuousOn.continuousAt _ ((hu j).mem_nhds (hcl j hj.1))
    change ContinuousOn (fun y => ∑ k : Fin 3, F j y i k * n j x k) (U j)
    exact continuousOn_finsetSum Finset.univ (f := fun k y => F j y i k * n j x k)
      fun k _ => (hf j i k).continuousOn.mul continuousOn_const
  refine (hc.tendsto.mono_left inf_le_left).congr' ?_
  filter_upwards [(hs j).filter_mono inf_le_right] with y hy
  simp only [hy]


/-- The explicit roof shear law is unnecessary for a finite smooth partition
with a single adjoining piece almost everywhere on the open sloping roof. -/
theorem roof_representation_of_pieces
    {N : Vec3 → Vec3} {n : Fin r → Vec3 → Vec3} {F : Fin r → Vec3 → Mat3}
    {U : Fin r → Set Vec3} {D : Set Vec2} {H φ c : ℝ}
    (hD : IsOpen D) (hne : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (h : HDivTraction (eikonalSolid D H φ) σ b t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hg : FluxGeometry (eikonalSolid D H φ) N)
    (hp : ∀ j, FluxGeometry (P j) (n j))
    (hsub : ∀ j, P j ⊆ eikonalSolid D H φ)
    (hv : volume.restrict (eikonalSolid D H φ) = ∑ j, volume.restrict (P j))
    (hu : ∀ j, IsOpen (U j)) (hcl : ∀ j, closure (P j) ⊆ U j)
    (hf : ∀ j i k, ContDiffOn ℝ 1 (fun x => F j x i k) (U j))
    (hs : ∀ j, F j =ᵐ[volume.restrict (P j)] σ)
    (hd : ∀ j, rowDiv (F j) =ᵐ[volume.restrict (P j)] b)
    (huniq : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H → ∃! j, x ∈ frontier (P j))
    (hn : ∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
      N x 2 < 0 ∧ ∀ v : Vec2,
        dotProduct (N x) (fderiv ℝ (graphParam (eikonalElevation D H φ)) (horiz x) v) = 0) :
    HasEikonalRoofRepresentation D H φ c σ b t := by
  have ht := piecewise_flux_limit h hg hp hsub hv hu hcl hf hs hd
  have har : HasEikonalGraphArea D H φ (boundaryArea (eikonalSolid D H φ)) :=
    ha.eikonal hD hne hfr hH hφ
  apply roof_representation_of_limits hD hne hfr hH hφ ha h hy.mc
  filter_upwards [har.ae_normal_iff hD hne hφ,hn,hg.unit,huniq,ht] with x he hx hunit hu' hlim
  intro hz
  rw [← (he hz (N x)).mpr ⟨hunit,hx hz⟩]
  exact hlim (hu' hz)

end GranularArching
