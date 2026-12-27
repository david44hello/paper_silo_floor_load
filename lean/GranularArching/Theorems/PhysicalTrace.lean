-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Body
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# A normal traction in H(div)

Use the rowwise weak normal functional, paired with scalar lifts.
The underlying metric for surface area is Euclidean, even though the
coordinate model for derivatives and volume uses the product norm.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

/-- Hausdorff area in Euclidean three-space, in Cartesian coordinates.
The diameter-based measure has the normalization factor π/4 in dimension two. -/
def euclideanArea : Measure Vec3 :=
  ENNReal.ofReal (Real.pi / 4) •
    (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 3))).map WithLp.ofLp

def boundaryArea (Ω : Set Vec3) : Measure Vec3 := euclideanArea.restrict (frontier Ω)

/-- Scalar weak normal functional represented by t in each row, tested
on lifts of boundary data. This defines a weak normal, without evaluating
a volume equivalence class pointwise on a surface. -/
def RepresentsNormal (Ω : Set Vec3) (σ : Vec3 → Mat3) (b t : Vec3 → Vec3) : Prop :=
  ∀ (U : Set Vec3), IsOpen U → closure Ω ⊆ U →
    ∀ (u : Vec3 → ℝ), ContDiffOn ℝ 1 u U → ∀ i : Fin 3,
      (∫ x in Ω, u x * b x i) + (∫ x in Ω, dotProduct (levelGrad u x) (σ x i)) =
        ∫ x, u x * t x i ∂boundaryArea Ω

/-- Square-integrable stress and divergence with an L¹ weak normal on a
bounded open region. Finite area is explicit. -/
structure HDivTraction (Ω : Set Vec3) (σ : Vec3 → Mat3) (b t : Vec3 → Vec3) : Prop where
  openSet : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  area : IsFiniteMeasure (boundaryArea Ω)
  stress : ∀ i j, MemLp (fun x => σ x i j) 2 (volume.restrict Ω)
  force : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict Ω)
  trace : ∀ i, Integrable (fun x => t x i) (boundaryArea Ω)
  pairing : RepresentsNormal Ω σ b t

variable {Ω U : Set Vec3} {σ : Vec3 → Mat3} {b t t' n : Vec3 → Vec3}

theorem boundaryArea_supported (Ω : Set Vec3) : ∀ᵐ x ∂boundaryArea Ω, x ∈ frontier Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

theorem HDivTraction.finite_volume (h : HDivTraction Ω σ b t) :
    IsFiniteMeasure (volume.restrict Ω) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact measure_lt_top_mono subset_closure h.bounded.isCompact_closure.measure_lt_top

private theorem integrable_mul_on {ν : Measure Vec3} {K S : Set Vec3}
    (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K)
    {u f : Vec3 → ℝ} (hu : ContinuousOn u K) (hf : Integrable f (ν.restrict S)) :
    Integrable (fun x => u x * f x) (ν.restrict S) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hu
  exact hf.bdd_mul ((hu.mono hSK).aestronglyMeasurable hS) (c := M)
    (ae_restrict_of_forall_mem hS fun x hx => hM x (hSK hx))

/-- The vector balance follows by summing the scalar normal pairings. -/
theorem HDivTraction.gaussGreen (h : HDivTraction Ω σ b t) :
    SatisfiesGaussGreen Ω (boundaryArea Ω) σ b t := by
  intro U v hU hΩ hv _ _ _
  let _ := h.finite_volume
  have hv' (i : Fin 3) : ContDiffOn ℝ 1 (fun x => v x i) U := by fun_prop
  have hc := h.bounded.isCompact_closure
  have h1 (i : Fin 3) : IntegrableOn (fun x => v x i * b x i) Ω volume :=
    integrable_mul_on hc h.openSet.measurableSet subset_closure ((hv' i).continuousOn.mono hΩ)
      ((h.force i).integrable (by norm_num))
  have h2 (i : Fin 3) : IntegrableOn (fun x => dotProduct (gradVec v x i) (σ x i)) Ω volume := by
    refine integrable_finsetSum Finset.univ fun j _ =>
      integrable_mul_on hc h.openSet.measurableSet subset_closure ?_
        ((h.stress i j).integrable (by norm_num))
    exact (((hv' i).continuousOn_fderiv_of_isOpen hU le_rfl).mono hΩ).clm_apply continuousOn_const
  have h3 (i : Fin 3) : Integrable (fun x => v x i * t x i) (boundaryArea Ω) :=
    integrable_mul_on hc isClosed_frontier.measurableSet frontier_subset_closure
      ((hv' i).continuousOn.mono hΩ) (h.trace i)
  unfold dotProduct at h2
  unfold dotProduct frobInner
  rw [integral_finsetSum _ (fun i _ => h1 i), integral_finsetSum _ (fun i _ => h2 i),
    integral_finsetSum _ (fun i _ => h3 i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h.pairing U hU hΩ _ (hv' i) i

/-- The common hypotheses for the load and moment estimates follow from
the weak trace data and the geometric disintegration of surface area. -/
theorem HDivTraction.body (h : HDivTraction Ω σ b t) {μ : Measure Vec3}
    (harea : boundaryArea Ω = μ) : Body Ω μ σ b t := by
  subst μ
  let _ := h.finite_volume
  exact ⟨h.area, ⟨closure Ω, h.bounded.isCompact_closure,
    ae_restrict_of_forall_mem h.openSet.measurableSet (fun _ hx => subset_closure hx),
    (boundaryArea_supported Ω).mono (fun _ hx => frontier_subset_closure hx)⟩,
    fun i j => (h.stress i j).integrable (by norm_num),
    fun i => (h.force i).integrable (by norm_num), h.trace, h.gaussGreen⟩

private theorem normal_le (h : HDivTraction Ω σ b t) (h' : HDivTraction Ω σ b t')
    (i : Fin 3) : ∀ᵐ x ∂boundaryArea Ω, t x i ≤ t' x i := by
  let _ := h.area
  have he := trace_ae_nonneg ((h'.trace i).sub (h.trace i)) (by
    intro u hu _
    have hi := (h.body rfl).boundary_mul hu.continuous (h.trace i)
    have hi' := (h'.body rfl).boundary_mul hu.continuous (h'.trace i)
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub hi' hi, ← h.pairing univ isOpen_univ (subset_univ _) u hu.contDiffOn i,
      ← h'.pairing univ isOpen_univ (subset_univ _) u hu.contDiffOn i, sub_self])
  filter_upwards [he] with x hx using sub_nonneg.mp hx

/-- Two surface representatives of the same weak normal agree a.e. -/
theorem HDivTraction.unique (h : HDivTraction Ω σ b t) (h' : HDivTraction Ω σ b t') :
    t =ᵐ[boundaryArea Ω] t' := by
  have he : ∀ᵐ x ∂boundaryArea Ω, ∀ i, t x i = t' x i :=
    ae_all_iff.mpr fun i => ((normal_le h h' i).and (normal_le h' h i)).mono
      fun _ hh => le_antisymm hh.1 hh.2
  exact he.mono fun _ hx => funext hx


/-- Classical divergence theorem against the Euclidean outward normal on a
bounded open set, a geometric input independent of the stress. -/
structure FluxGeometry (Ω : Set Vec3) (n : Vec3 → Vec3) : Prop where
  openSet : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  area : IsFiniteMeasure (boundaryArea Ω)
  unit : ∀ᵐ x ∂boundaryArea Ω, vec3NormSq (n x) = 1
  integrable : ∀ j, Integrable (fun x => n x j) (boundaryArea Ω)
  flux : ∀ U : Set Vec3, IsOpen U → closure Ω ⊆ U →
    ∀ v : Vec3 → Vec3, ContDiffOn ℝ 1 v U →
      (∫ x in Ω, (gradVec v x).trace) = ∫ x, dotProduct (v x) (n x) ∂boundaryArea Ω

/-- Classical divergence, one component for each row. -/
def rowDiv (σ : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  fun i => (gradVec (fun y => σ y i) x).trace

private theorem rowDiv_continuous (hU : IsOpen U)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun y => σ y i j) U) (i : Fin 3) :
    ContinuousOn (fun x => rowDiv σ x i) U := by
  unfold rowDiv Matrix.trace
  exact continuousOn_finsetSum _ fun j _ =>
    ((hs i j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

private theorem row_product_rule (hU : IsOpen U)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun y => σ y i j) U) {u : Vec3 → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (i : Fin 3) {x : Vec3} (hx : x ∈ U) :
    (gradVec (fun y => u y • σ y i) x).trace =
      u x * rowDiv σ x i + dotProduct (levelGrad u x) (σ x i) := by
  unfold rowDiv Matrix.trace dotProduct
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd := ((hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have he := (((hs i j).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  change fderiv ℝ (fun y => u y * σ y i j) x (Pi.single j 1) = _
  rw [(hd.fun_mul he).fderiv]
  change u x * gradVec (fun y => σ y i) x j j + σ x i j * levelGrad u x j =
    u x * gradVec (fun y => σ y i) x j j + levelGrad u x j * σ x i j
  rw [mul_comm (σ x i j)]

private theorem memLp_on_body {f : Vec3 → ℝ} (ho : IsOpen Ω)
    (hc : IsCompact (closure Ω)) (hf : ContinuousOn f (closure Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_lt_top_mono subset_closure hc.measure_lt_top
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet)
    M (ae_restrict_of_forall_mem ho.measurableSet fun x hx => hM x (subset_closure hx))

/-- Ordinary C¹ stress has the weak normal represented by the matrix-normal product. -/
theorem FluxGeometry.smooth (g : FluxGeometry Ω n)
    (hU : IsOpen U) (hΩ : closure Ω ⊆ U)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun y => σ y i j) U) :
    HDivTraction Ω σ (rowDiv σ) (fun x => (σ x).mulVec (n x)) := by
  have hc := g.bounded.isCompact_closure
  refine ⟨g.openSet,g.bounded,g.area,fun i j => memLp_on_body g.openSet hc
    ((hs i j).continuousOn.mono hΩ),fun i => memLp_on_body g.openSet hc
    ((rowDiv_continuous hU hs i).mono hΩ),?_,?_⟩
  · intro i
    exact integrable_finsetSum Finset.univ fun j _ =>
      integrable_mul_on hc isClosed_frontier.measurableSet frontier_subset_closure
        ((hs i j).continuousOn.mono hΩ) (g.integrable j)
  intro V hV hsub u hu i
  have hT : closure Ω ⊆ U ∩ V := subset_inter hΩ hsub
  have hv : ContDiffOn ℝ 1 (fun y => u y • σ y i) (U ∩ V) :=
    (hu.mono inter_subset_right).smul (contDiffOn_pi.mpr fun j => (hs i j).mono inter_subset_left)
  have hgg := g.flux _ (hU.inter hV) hT _ hv
  simp only [smul_dotProduct, smul_eq_mul] at hgg
  have h1 : IntegrableOn (fun x => u x * rowDiv σ x i) Ω volume :=
    (ContinuousOn.integrableOn_compact hc ((hu.continuousOn.mono hsub).mul
      ((rowDiv_continuous hU hs i).mono hΩ))).mono_set subset_closure
  have h2 : IntegrableOn (fun x => dotProduct (levelGrad u x) (σ x i)) Ω volume := by
    refine IntegrableOn.mono_set ?_ (subset_closure (s := Ω))
    apply ContinuousOn.integrableOn_compact hc
    exact continuousOn_finsetSum Finset.univ fun j _ => (((hu.continuousOn_fderiv_of_isOpen
      hV le_rfl).mono hsub).clm_apply continuousOn_const).mul ((hs i j).continuousOn.mono hΩ)
  rw [← integral_add h1 h2]
  refine Eq.trans ?_ hgg
  exact setIntegral_congr_fun g.openSet.measurableSet fun x hx =>
    (row_product_rule (hU.inter hV) (fun a j => (hs a j).mono inter_subset_left)
      (hu.mono inter_subset_right) i (hT (subset_closure hx))).symm

/-- A supplied weak traction for smooth stress cannot differ on a set of positive area. -/
theorem HDivTraction.eq_mulVec (h : HDivTraction Ω σ (rowDiv σ) t) (g : FluxGeometry Ω n)
    (hU : IsOpen U) (hΩ : closure Ω ⊆ U)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun y => σ y i j) U) :
    t =ᵐ[boundaryArea Ω] fun x => (σ x).mulVec (n x) :=
  h.unique (g.smooth hU hΩ hs)


private theorem HDivTraction.gradient_integrable (h : HDivTraction Ω σ b t)
    (hU : IsOpen U) (hΩ : closure Ω ⊆ U)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ 1 u U) (i : Fin 3) :
    IntegrableOn (fun x => dotProduct (levelGrad u x) (σ x i)) Ω volume := by
  let _ := h.finite_volume
  exact integrable_finsetSum Finset.univ fun j _ =>
    integrable_mul_on h.bounded.isCompact_closure h.openSet.measurableSet subset_closure
      (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hΩ).clm_apply continuousOn_const)
      ((h.stress i j).integrable (by norm_num))

/-- Adding a constant isotropic stress does not change the body force. -/
theorem HDivTraction.shift (h : HDivTraction Ω σ b t) (g : FluxGeometry Ω n) (a : ℝ) :
    HDivTraction Ω (fun x => σ x + a • (1 : Mat3)) b (fun x => t x + a • n x) := by
  let A := a • (1 : Mat3)
  have hA := g.smooth (σ := fun _ => A) isOpen_univ (subset_univ _)
    (fun _ _ => contDiffOn_const)
  have h0 : rowDiv (fun _ => A) = fun _ => 0 := by
    ext x i
    simp [rowDiv, gradVec_const]
  have hn : (fun x => A.mulVec (n x)) = fun x => a • n x := by
    ext x i
    simp [A, Matrix.smul_mulVec]
  rw [h0,hn] at hA
  refine ⟨h.openSet, h.bounded, h.area,
    fun i j => (h.stress i j).add (hA.stress i j), h.force,
    fun i => (h.trace i).add (hA.trace i), ?_⟩
  intro V ho hs u hu i
  have ht := h.pairing V ho hs u hu i
  have htA := hA.pairing V ho hs u hu i
  simp only [Pi.zero_apply, mul_zero, integral_zero, zero_add] at htA
  have hc := h.bounded.isCompact_closure
  have hi := integrable_mul_on hc isClosed_frontier.measurableSet frontier_subset_closure
    (hu.continuousOn.mono hs) (h.trace i)
  have hi' := integrable_mul_on hc isClosed_frontier.measurableSet frontier_subset_closure
    (hu.continuousOn.mono hs) (hA.trace i)
  change (∫ x in Ω, u x * b x i) +
    (∫ x in Ω, dotProduct (levelGrad u x) (σ x i + A i)) =
    ∫ x, u x * (t x i + (a • n x) i) ∂boundaryArea Ω
  simp_rw [dotProduct_add, mul_add]
  rw [integral_add (h.gradient_integrable ho hs hu i) (hA.gradient_integrable ho hs hu i),
    ← add_assoc, ht, htA]
  exact (integral_add hi hi').symm

/-- Proposition 2.1 on a supporting boundary patch, including cohesion.
The shift is made inside the proof from the weak normal functional. -/
theorem cohesive_patch_transmission {φ c : ℝ}
    (h : HDivTraction Ω σ b t) (g : FluxGeometry Ω n)
    (C : SupportingChart Ω (boundaryArea Ω))
    (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (hMC : ∀ᵐ x ∂volume.restrict Ω, InMohrCoulomb φ c (σ x)) :
    ∀ᵐ x ∂boundaryArea Ω, C.s x = 0 → 0 < C.w x → C.n x = n x →
      -c / Real.tan φ ≤ dotProduct (n x) (t x) ∧
      vec3Norm (t x - dotProduct (n x) (t x) • n x) ≤
        dotProduct (n x) (t x) * Real.tan φ + c := by
  let _ := h.area
  let a := c / Real.tan φ
  have hs := (h.shift g a).body rfl
  have ht := trace_on_chart C hφ hs.gg hs.tests hMC
  filter_upwards [ht,g.unit] with x hx hn
  intro he hw hnx
  have hp := hx he hw
  rw [hnx] at hp
  have heq : dotProduct (n x) (t x + a • n x) = dotProduct (n x) (t x) + a := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, show dotProduct (n x) (n x) = 1 from hn, mul_one]
  unfold ConeTrace at hp
  rw [heq, add_smul, add_sub_add_right_eq_sub, add_mul,
    show a * Real.tan φ = c from div_mul_cancel₀ _ (tan_pos_of_mem_Ioo hφ).ne'] at hp
  rw [neg_div]
  exact ⟨by change -a ≤ _; linarith [hp.1],hp.2⟩

end GranularArching
