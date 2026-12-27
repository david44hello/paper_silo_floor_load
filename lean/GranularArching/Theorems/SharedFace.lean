-- Copyright (C) Dave Goel 2026--now. All rights reserved.
module

public import GranularArching.Theorems.Continuum
public import GranularArching.Theorems.CapLevel

/-! # Locality of the normal trace

Two bodies occupying the same side of a shared boundary have the same
weak traction there if stress and divergence agree. Squaring a cutoff
ensures that both it and its derivative vanish off the open comparison set.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Topology
open MeasureTheory Set Filter

namespace GranularArching

variable {A B V : Set Vec3} {σ : Vec3 → Mat3} {b t t' : Vec3 → Vec3}

private theorem closure_local (hv : IsOpen V) (he : V ∩ A = V ∩ B) {x : Vec3}
    (hx : x ∈ V) (ha : x ∈ closure A) : x ∈ closure B := by
  rw [mem_closure_iff] at ha ⊢
  intro U hu hxu
  obtain ⟨y,⟨hy,hv'⟩,hy'⟩ := ha (U ∩ V) (hu.inter hv) ⟨hxu,hx⟩
  have h : y ∈ V ∩ B := he ▸ (show y ∈ V ∩ A from ⟨hv',hy'⟩)
  exact ⟨y,hy,h.2⟩

private theorem area_local (ha : IsOpen A) (hb : IsOpen B) (hv : IsOpen V)
    (he : V ∩ A = V ∩ B) : (boundaryArea A).restrict V = (boundaryArea B).restrict V := by
  unfold boundaryArea
  rw [Measure.restrict_restrict hv.measurableSet, Measure.restrict_restrict hv.measurableSet]
  congr 1
  rw [frontier, frontier, ha.interior_eq, hb.interior_eq]
  ext x
  constructor
  · rintro ⟨hx, hxa, hna⟩
    exact ⟨hx,closure_local hv he hx hxa,fun hx' => hna
      (show x ∈ V ∩ A from he.symm ▸ (show x ∈ V ∩ B from ⟨hx,hx'⟩)).2⟩
  · rintro ⟨hx, hxb, hnb⟩
    exact ⟨hx,closure_local hv he.symm hx hxb,fun hx' => hnb
      (show x ∈ V ∩ B from he ▸ (show x ∈ V ∩ A from ⟨hx,hx'⟩)).2⟩

private theorem volume_local {f : Vec3 → ℝ} (hv : IsOpen V) (he : V ∩ A = V ∩ B)
    (hf : ∀ x ∉ V, f x = 0) : ∫ x in A, f x = ∫ x in B, f x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict A) hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict B) hf,
    Measure.restrict_restrict hv.measurableSet, Measure.restrict_restrict hv.measurableSet, he]

/-- The weak normal functional localized to an open set V. No traction
density on the rest of the boundary is required. -/
structure PatchNormal (A V : Set Vec3) (σ : Vec3 → Mat3) (b t : Vec3 → Vec3) : Prop where
  openSet : IsOpen A
  bounded : Bornology.IsBounded A
  area : IsFiniteMeasure ((boundaryArea A).restrict V)
  trace : ∀ i, IntegrableOn (fun x => t x i) V (boundaryArea A)
  pairing : ∀ u : Vec3 → ℝ, ContDiff ℝ 1 u → (∀ x ∉ V, u x = 0) →
    (∀ x ∉ V, levelGrad u x = 0) → ∀ i : Fin 3,
    (∫ x in A, u x * b x i) + (∫ x in A, dotProduct (levelGrad u x) (σ x i)) =
      ∫ x, u x * t x i ∂boundaryArea A

theorem HDivTraction.patch (h : HDivTraction A σ b t) (V : Set Vec3) :
    PatchNormal A V σ b t := by
  let _ := h.area
  exact ⟨h.openSet,h.bounded,inferInstance,fun i => (h.trace i).integrableOn,
    fun u hu _ _ => h.pairing univ isOpen_univ (subset_univ _) u hu.contDiffOn⟩

theorem PatchNormal.restrict {W : Set Vec3} (h : PatchNormal A V σ b t) (hw : W ⊆ V) :
    PatchNormal A W σ b t := by
  let _ := h.area
  exact ⟨h.openSet,h.bounded,isFiniteMeasure_of_le _ (Measure.restrict_mono hw le_rfl),
    fun i => (h.trace i).mono_set hw,
    fun u hu h0 hd => h.pairing u hu (fun x hx => h0 x (mt (@hw x) hx))
      (fun x hx => hd x (mt (@hw x) hx))⟩

theorem PatchNormal.integrable_test (h : PatchNormal A V σ b t)
    (i : Fin 3) {v : Vec3 → ℝ} (hv : Continuous v) :
    Integrable (fun x => v x * t x i) ((boundaryArea A).restrict V) :=
  integrable_of_compact_weight h.bounded.isCompact_closure
    (ae_restrict_of_ae ((boundaryArea_supported A).mono (fun _ hx => frontier_subset_closure hx)))
    hv (h.trace i)

private theorem local_pairings (h : PatchNormal A V σ b t) (h' : PatchNormal B V σ b t')
    (hv : IsOpen V) (he : V ∩ A = V ∩ B) (i : Fin 3)
    {u : Vec3 → ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : ∀ x ∉ V, u x = 0) (hd : ∀ x ∉ V, levelGrad u x = 0) :
    ∫ x in V, u x * t x i ∂boundaryArea A = ∫ x in V, u x * t' x i ∂boundaryArea A := by
  have hm := area_local h.openSet h'.openSet hv he
  have ht (r : Vec3 → Vec3) : ∀ x ∉ V, u x * r x i = 0 :=
    fun x hx => by rw [h0 x hx,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (ht t), hm,
    setIntegral_eq_integral_of_forall_compl_eq_zero (ht t'),
    ← h.pairing u hu h0 hd i,
    ← h'.pairing u hu h0 hd i,
    volume_local hv he (ht b)]
  congr 1
  apply volume_local hv he
  intro x hx
  simp [hd x hx]

private theorem le_local (h : PatchNormal A V σ b t) (h' : PatchNormal B V σ b t')
    (hv : IsOpen V) (he : V ∩ A = V ∩ B) (i : Fin 3) :
    ∀ᵐ x ∂(boundaryArea A).restrict V, t x i ≤ t' x i := by
  let _ := h.area
  have hm := area_local h.openSet h'.openSet hv he
  obtain ⟨w,hw,hc,_⟩ := hv.exists_contDiff_support_eq (n := 1)
  have hcw : ContDiff ℝ 1 w := hc
  have hi (v : Vec3 → ℝ) (hd : Continuous v) :
      Integrable (fun x => v x * t x i) ((boundaryArea A).restrict V) :=
    h.integrable_test i hd
  have hi' (v : Vec3 → ℝ) (hd : Continuous v) :
      Integrable (fun x => v x * t' x i) ((boundaryArea A).restrict V) := by
    rw [hm]
    exact h'.integrable_test i hd
  let f := fun x => w x ^ 2 * t' x i - w x ^ 2 * t x i
  have hf : Integrable f ((boundaryArea A).restrict V) :=
    (hi' _ (hcw.continuous.pow 2)).sub (hi _ (hcw.continuous.pow 2))
  have hn : ∀ᵐ x ∂(boundaryArea A).restrict V, 0 ≤ f x := by
    apply trace_ae_nonneg hf
    intro ψ hψ _
    let u := fun x => ψ x * (w x * w x)
    have hu : ContDiff ℝ 1 u := hψ.mul (hcw.mul hcw)
    have h0 (x : Vec3) (hx : x ∉ V) : w x = 0 := Function.notMem_support.mp (hw.symm ▸ hx)
    have hd (x : Vec3) (hx : x ∉ V) : levelGrad u x = 0 := by
      have dw := (hcw.differentiable one_ne_zero x).hasFDerivAt
      have dp := (hψ.differentiable one_ne_zero x).hasFDerivAt
      ext j
      unfold levelGrad u
      rw [(dp.fun_mul (dw.fun_mul dw)).fderiv]
      simp [h0 x hx]
    have hpair := local_pairings h h' hv he i hu (fun x hx => by simp [u,h0 x hx]) hd
    have hrew (x : Vec3) : ψ x * f x = u x * t' x i - u x * t x i := by
      unfold u f
      ring
    simp_rw [hrew]
    rw [integral_sub (hi' u hu.continuous) (hi u hu.continuous), hpair, sub_self]
  filter_upwards [hn,ae_restrict_mem hv.measurableSet] with x hx hxv
  have hw' : w x ≠ 0 := show x ∈ Function.support w from hw.symm ▸ hxv
  exact le_of_mul_le_mul_left (sub_nonneg.mp hx) (sq_pos_of_ne_zero hw')

/-- Equality of tractions on an open set where the two domains coincide. -/
theorem PatchNormal.locality (h : PatchNormal A V σ b t) (h' : PatchNormal B V σ b t')
    (hv : IsOpen V) (he : V ∩ A = V ∩ B) :
    ∀ᵐ x ∂boundaryArea A, x ∈ V → t x = t' x := by
  apply (ae_restrict_iff' hv.measurableSet).mp
  have hh : ∀ᵐ x ∂(boundaryArea A).restrict V, ∀ i, t x i = t' x i := by
    apply ae_all_iff.mpr
    intro i
    have hl := le_local h' h hv he.symm i
    rw [← area_local h.openSet h'.openSet hv he] at hl
    filter_upwards [le_local h h' hv he i, hl] with x h1 h2 using le_antisymm h1 h2
  exact hh.mono fun _ hx => funext hx


theorem HDivTraction.locality (h : HDivTraction A σ b t) (h' : HDivTraction B σ b t')
    (hv : IsOpen V) (he : V ∩ A = V ∩ B) :
    ∀ᵐ x ∂boundaryArea A, x ∈ V → t x = t' x :=
  (h.patch V).locality (h'.patch V) hv he

variable {D : Set Vec2} {H φ : ℝ}

/-- A prism in a slab may terminate at any subset of a larger floor. -/
def ContainsPrism (A : Set Vec3) (D : Set Vec2) (H : ℝ) : Prop :=
  siloDomain D H ⊆ A ∧ ∀ x ∈ A, horiz x ∈ D → 0 < x 2 ∧ x 2 < H

theorem ContainsPrism.silo (D : Set Vec2) (H : ℝ) : ContainsPrism (siloDomain D H) D H :=
  ⟨Subset.rfl,fun _ hx _ => hx.2⟩

theorem ContainsPrism.hopper {Z0 α : ℝ} (hHZ : H < Z0) :
    ContainsPrism (hopperDomain Z0 H α) (disk2 (hopperRadius Z0 α H)) H := by
  refine ⟨?_,fun _ hx _ => ⟨hx.1,hx.2.1⟩⟩
  intro x hx
  exact ⟨hx.2.1,hx.2.2,lt_of_lt_of_le hx.1 (hopperRadius_sq_antitone α hx.2.2.le hHZ.le)⟩

private theorem project_point (p : Vec2) (z : ℝ) : horiz (mkVec3 p z) = p := by
  ext i
  fin_cases i <;> rfl

/-- U need only contain the two planar faces. Other components of the
ambient body over the same horizontal coordinates are allowed away from U. -/
def SharedPrismFaces (A U : Set Vec3) (D : Set Vec2) (H : ℝ) : Prop :=
  IsOpen U ∧ (∀ p ∈ D, mkVec3 p 0 ∈ U ∧ mkVec3 p H ∈ U) ∧
    ∀ x ∈ U, horiz x ∈ D → (x ∈ A ↔ 0 < x 2 ∧ x 2 < H)

theorem ContainsPrism.faces (h : ContainsPrism A D H) : SharedPrismFaces A univ D H :=
  ⟨isOpen_univ,fun _ _ => ⟨trivial,trivial⟩,fun x _ hd => ⟨fun hx => h.2 x hx hd,
    fun hz => h.1 ⟨hd,hz⟩⟩⟩

theorem SharedPrismFaces.local_prism (hD : IsOpen D) (H : ℝ) :
    SharedPrismFaces (siloDomain D H) {x | horiz x ∈ D} D H := by
  have hc : Continuous horiz := by unfold horiz; fun_prop
  refine ⟨hD.preimage hc,fun p hp => ?_,fun _ _ hd => ⟨fun hx => hx.2,fun hz => ⟨hd,hz⟩⟩⟩
  simpa only [mem_ofPred_eq,project_point] using And.intro hp hp

variable {U : Set Vec3}

private theorem shared_strip (hpr : SharedPrismFaces A U D H)
    (hv : ∀ x ∈ V, horiz x ∈ D) (he : V ∩ eikonalSolid D H φ = V ∩ siloDomain D H) :
    (V ∩ U) ∩ eikonalSolid D H φ = (V ∩ U) ∩ A := by
  ext x
  constructor
  · rintro ⟨⟨hx,hu⟩,hy⟩
    exact ⟨⟨hx,hu⟩,(hpr.2.2 x hu (hv x hx)).mpr
      (eikonalSolid_subset_siloDomain D H φ hy).2⟩
  · rintro ⟨⟨hx,hu⟩,hy⟩
    have hh : x ∈ V ∩ siloDomain D H := ⟨hx,hv x hx,(hpr.2.2 x hu (hv x hx)).mp hy⟩
    exact ⟨⟨hx,hu⟩,(he.symm ▸ hh : x ∈ V ∩ eikonalSolid D H φ).2⟩

/-- On the lower face, weak tractions from the eikonal solid and the
containing silo, hopper or overburden agree up to planar null sets. -/
theorem eikonal_floor_agrees (hD : IsOpen D) (hp : D ≠ univ)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (harea : boundaryArea (eikonalSolid D H φ) = eikonalBoundaryMeasure D H φ)
    (h : HDivTraction (eikonalSolid D H φ) σ b t) (h' : PatchNormal A U σ b t')
    (hpr : SharedPrismFaces A U D H) :
    ∀ᵐ p ∂volume.restrict D, t (mkVec3 p H) = t' (mkVec3 p H) := by
  let V := {x : Vec3 | horiz x ∈ D ∧ eikonalElevation D H φ (horiz x) < x 2}
  have hc : Continuous horiz := by unfold horiz; fun_prop
  have ho : IsOpen V := (hD.preimage hc).inter
    (isOpen_lt ((lipschitz_eikonalElevation D H φ).choose_spec.continuous.comp hc)
      (continuous_apply 2))
  have he : V ∩ eikonalSolid D H φ = V ∩ siloDomain D H := by
    have hpr := ContainsPrism.silo D H
    ext x
    exact ⟨fun hx => ⟨hx.1,hpr.1 (eikonalSolid_subset_siloDomain D H φ hx.2)⟩,
      fun hx => ⟨hx.1,hx.1.1,hx.1.2,(hpr.2 x hx.2 hx.1.1).2⟩⟩
  have he' := shared_strip (V := V) hpr (fun _ hx => hx.1) he
  have hl := (h.patch (V ∩ U)).locality (h'.restrict inter_subset_right) (ho.inter hpr.1) he'
  rw [harea,eikonalBoundaryMeasure,ae_add_measure_iff,ae_add_measure_iff] at hl
  have hm := ae_of_ae_map (μ := volume.restrict D) (measurable_mkVec3_const H).aemeasurable hl.1.1
  filter_upwards [hm,ae_restrict_mem hD.measurableSet] with p hx hm'
  apply hx
  simp only [mem_inter_iff, V, mem_ofPred_eq, project_point]
  exact ⟨⟨hm',eikonalElevation_lt_height hD hp hH hφ hm'⟩,(hpr.2.1 p hm').2⟩

/-- On the cap, the strict distance inequality gives a common open patch. -/
theorem eikonal_cap_agrees (hD : IsOpen D) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (harea : boundaryArea (eikonalSolid D H φ) = eikonalBoundaryMeasure D H φ)
    (h : HDivTraction (eikonalSolid D H φ) σ b t) (h' : PatchNormal A U σ b t')
    (hpr : SharedPrismFaces A U D H)
    (hstrict : ∀ᵐ p ∂volume.restrict (eikonalCapProj D H φ), H * Real.tan φ < distBoundary D p) :
    ∀ᵐ p ∂volume.restrict (eikonalCapProj D H φ), t (mkVec3 p 0) = t' (mkVec3 p 0) := by
  let V := {x : Vec3 | horiz x ∈ D ∧ H * Real.tan φ < distBoundary D (horiz x)}
  have hc : Continuous horiz := by unfold horiz; fun_prop
  have ho : IsOpen V := (hD.preimage hc).inter
    (isOpen_lt continuous_const ((continuous_distBoundary D).comp hc))
  have he : V ∩ eikonalSolid D H φ = V ∩ siloDomain D H := by
    have hpr := ContainsPrism.silo D H
    ext x
    refine ⟨fun hx => ⟨hx.1,hpr.1 (eikonalSolid_subset_siloDomain D H φ hx.2)⟩,?_⟩
    rintro ⟨⟨hd,ht⟩,ha⟩
    obtain ⟨hz,hu⟩ := hpr.2 x ha hd
    refine ⟨⟨hd,ht⟩,hd,?_,hu⟩
    change eikonalElevation D H φ (horiz x) < x 2
    rw [(eikonalElevation_on_cap hφ ⟨hd,fun hh => (not_lt_of_ge ht.le) hh.2⟩).1]
    exact hz
  have he' := shared_strip (V := V) hpr (fun _ hx => hx.1) he
  have hl := (h.patch (V ∩ U)).locality (h'.restrict inter_subset_right) (ho.inter hpr.1) he'
  rw [harea,eikonalBoundaryMeasure,ae_add_measure_iff,ae_add_measure_iff] at hl
  have hm := ae_of_ae_map (measurable_mkVec3_const 0).aemeasurable hl.1.2
  have hmeas : MeasurableSet (eikonalCapProj D H φ) :=
    hD.measurableSet.diff (measurableSet_eikonalRoofProj hD H φ)
  filter_upwards [hm,hstrict,ae_restrict_mem hmeas] with p hx hs he'
  apply hx
  simp only [mem_inter_iff, V, mem_ofPred_eq, project_point]
  exact ⟨⟨he'.1,hs⟩,(hpr.2.1 p he'.1).1⟩


/-- Both horizontal loads on the subdomain coincide with the physical loads.
The threshold level of the cap is negligible by the eikonal equation. -/
theorem common_loads (hD : IsOpen D) (hp : D ≠ univ)
    (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (harea : boundaryArea (eikonalSolid D H φ) = eikonalBoundaryMeasure D H φ)
    (h : HDivTraction (eikonalSolid D H φ) σ b t) (h' : PatchNormal A U σ b t')
    (hpr : SharedPrismFaces A U D H) :
    bottomForce D H t = bottomForce D H t' ∧
    topSurcharge (eikonalCapProj D H φ) t = topSurcharge (eikonalCapProj D H φ) t' := by
  constructor
  · apply integral_congr_ae
    filter_upwards [eikonal_floor_agrees hD hp hH hφ harea h h' hpr] with p hpt
    simp only [hpt]
  · apply integral_congr_ae
    filter_upwards [eikonal_cap_agrees hD hφ harea h h' hpr
      (cap_strict_ae hD hp hH hφ)] with p hpt
    simp only [hpt]

theorem eikonal_height_positive (hD : IsOpen D) (hp : D ≠ univ) (hne : D.Nonempty)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2) :
    0 < ∫ p in D, eikonalHeight D H φ p := by
  have hgt (p : Vec2) (h : p ∈ D) : 0 < eikonalHeight D H φ p :=
    lt_min hH (div_pos (exists_nearest_frontier hD hp h).1 (tan_pos_of_mem_Ioo hφ))
  have hc : Continuous (eikonalHeight D H φ) :=
    continuous_const.min ((continuous_distBoundary D).div_const _)
  have hi : IntegrableOn (eikonalHeight D H φ) D volume := by
    apply Integrable.mono' (integrableOn_const (C := H) hfin) hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hx
    rw [Real.norm_of_nonneg (hgt p hx).le]
    exact min_le_left _ _
  have hn : 0 ≤ᵐ[volume.restrict D] eikonalHeight D H φ :=
    ae_restrict_of_forall_mem hD.measurableSet fun p h => (hgt p h).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  exact (hD.measure_pos volume hne).trans_le
    (measure_mono fun p hx => ⟨(hgt p hx).ne',hx⟩)

/-- The physical floor in any containing prism, at every positive height.
The conclusion uses only the ambient floor and cap tractions. There is no
wall or floor friction assumption. This applies to a silo, a trapdoor or
the outlet prism of a converging hopper. -/
theorem local_floor {ρ g c : ℝ}
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : SharedPrismFaces A U D H)
    (hA : PatchNormal A U σ (fun _ => (ρ * g) • eZ) t')
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField (eikonalSolid D H φ) σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    bottomForce D H t' ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      topSurcharge (eikonalCapProj D H φ) t' -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) ∧
    (D.Nonempty → 0 < ρ * g → c = 0 → 0 ≤ topSurcharge (eikonalCapProj D H φ) t' →
      0 < bottomForce D H t') := by
  have harea := (ha.eikonal hD hp hfr hH hφ).eq_eikonalBoundaryMeasure hD hp hφ
  obtain ⟨hf,hc⟩ := common_loads hD hp hH hφ harea h hA hpr
  have hresult := continuum_eikonal hD hp hfr hfin hH hφ ha h hy hl
  rw [hf,hc] at hresult
  refine ⟨hresult,?_⟩
  intro hne hρ hc0 hq
  rw [hc0, zero_div, zero_mul, sub_zero] at hresult
  exact (add_pos_of_pos_of_nonneg (mul_pos hρ
    (eikonal_height_positive hD hp hne hfin hH hφ)) hq).trans_le hresult

/-- Global specialization of the local load estimate. -/
theorem physical_floor {ρ g c : ℝ}
    (hD : IsOpen D) (hp : D ≠ univ) (hfr : volume (frontier D) = 0)
    (hfin : volume D ≠ ⊤) (hH : 0 < H) (hφ : 0 < φ ∧ φ < Real.pi / 2)
    (ha : SatisfiesGraphAreaFormula euclideanArea)
    (hpr : ContainsPrism A D H)
    (hA : HDivTraction A σ (fun _ => (ρ * g) • eZ) t')
    (h : HDivTraction (eikonalSolid D H φ) σ (fun _ => (ρ * g) • eZ) t)
    (hy : YieldField A σ φ c)
    (hl : HasGraphShearTrace (eikonalElevation D H φ) H φ c (boundaryArea (eikonalSolid D H φ)) t ∨
      (∀ᵐ x ∂boundaryArea (eikonalSolid D H φ), x 2 ∈ Ioo 0 H →
        OneSidedFlux (eikonalSolid D H φ) σ x
          (graphNormal (eikonalElevation D H φ) (horiz x)) (t x))) :
    bottomForce D H t' ≥ ρ * g * (∫ p in D, eikonalHeight D H φ p) +
      topSurcharge (eikonalCapProj D H φ) t' -
      (c / Real.tan φ) * volume.real (eikonalRoofProj D H φ) ∧
    (D.Nonempty → 0 < ρ * g → c = 0 → 0 ≤ topSurcharge (eikonalCapProj D H φ) t' →
      0 < bottomForce D H t') := by
  have hsub := (eikonalSolid_subset_siloDomain D H φ).trans hpr.1
  exact local_floor hD hp hfr hfin hH hφ ha hpr.faces (hA.patch univ) h
    (Or.inl (ae_restrict_of_ae_restrict_of_subset hsub hy.mc)) hl

end GranularArching
