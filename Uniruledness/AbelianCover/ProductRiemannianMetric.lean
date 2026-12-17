import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Uniruledness.AbelianCover.ProductTangentCoordinates

/-!
# Product metrics on the native tangent bundle
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousLinearMap Filter Set Bornology
open scoped Manifold ContDiff Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 4500000

private abbrev Form (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  P →L[ℝ] P →L[ℝ] ℝ

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 1 M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) 1 N]

private def pullbackFormLinear (L : F →L[ℝ] E) : Form E →L[ℝ] Form F := by
  let A : Form E →ₗ[ℝ] Form F :=
    { toFun := fun b => b.bilinearComp L L
      map_add' := fun b c => by ext v w; rfl
      map_smul' := fun r b => by ext v w; rfl }
  refine LinearMap.mkContinuous (E := Form E) (F := Form F) A (‖L‖ * ‖L‖) (fun b => ?_)
  change ‖b.bilinearComp L L‖ ≤ (‖L‖ * ‖L‖) * ‖b‖
  calc
    ‖b.bilinearComp L L‖ = ‖(b.comp L).flip.comp L‖ := opNorm_flip _
    _ ≤ ‖(b.comp L).flip‖ * ‖L‖ := opNorm_comp_le _ _
    _ = ‖b.comp L‖ * ‖L‖ := by rw [opNorm_flip]
    _ ≤ (‖b‖ * ‖L‖) * ‖L‖ := mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg L)
    _ = (‖L‖ * ‖L‖) * ‖b‖ := by ring

private def productInnerForm (g : Form E) (h : Form F) : Form (E × F) :=
  pullbackFormLinear (ContinuousLinearMap.fst ℝ E F) g +
    pullbackFormLinear (ContinuousLinearMap.snd ℝ E F) h

@[simp] private theorem productInnerForm_apply (g : Form E) (h : Form F) (v w : E × F) :
    productInnerForm g h v w = g v.1 w.1 + h v.2 w.2 := by
  simp [productInnerForm, pullbackFormLinear]

private abbrev RealTangentMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 1 M] (n : ℕ∞ω) :=
  ContMDiffRiemannianMetric (𝓘(ℝ, E)) n E (TangentSpace (M := M) (𝓘(ℝ, E)))

private def tangentMetricFiberForm {n : ℕ∞ω} (g : RealTangentMetric E M n) (p : M) : Form E :=
  g.inner p

private theorem realTangentMetric_nonneg {n : ℕ∞ω} (g : RealTangentMetric E M n)
    (p : M) (v : TangentSpace (𝓘(ℝ, E)) p) : 0 ≤ g.inner p v v := by
  rcases eq_or_ne v 0 with h | h
  · simp [h]
  · exact (g.pos p v h).le

/-- Read a tangent metric as a bilinear map in a specified chart. -/
def tangentMetricChartForm {n : ℕ∞ω} (g : RealTangentMetric E M n) (p q : M) : Form E :=
  (trivializationAt (Form E) (fun x : M => TangentSpace (𝓘(ℝ, E)) x →L[ℝ]
    TangentSpace (𝓘(ℝ, E)) x →L[ℝ] ℝ) p ⟨q, g.inner q⟩).2

private theorem tangentMetricChartForm_contMDiffAt {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (p : M) :
    ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, Form E)) n (tangentMetricChartForm g p) p :=
  (contMDiffAt_section_iff p).mp (g.contMDiff p)

/-- The chart metric applies the inverse tangent coordinate change
to each input before evaluating the metric in that fiber. -/
theorem tangentMetricChartForm_apply {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (p q : M) (hq : q ∈ (chartAt E p).source) (v w : E) :
    tangentMetricChartForm g p q v w = g.inner q
      (tangentCoordChange (𝓘(ℝ, E)) p q q v) (tangentCoordChange (𝓘(ℝ, E)) p q q w) := by
  let I := 𝓘(ℝ, E)
  let t := trivializationAt E (TangentSpace (M := M) I) p
  have ht : q ∈ t.baseSet := hq
  have hTriv : q ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by
    change q ∈ (univ : Set M)
    trivial
  have hSymm (z : E) : t.symm q z = tangentCoordChange I p q q z := by
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) t ht,
      TangentBundle.symmL_trivializationAt_eq_core ht]
    rfl
  unfold tangentMetricChartForm
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ ht ht hTriv, hSymm, hSymm]
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hTriv]
  rfl

private abbrev ProdRealModel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := (𝓘(ℝ, E)).prod (𝓘(ℝ, F))

private def productTangentInner {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (h : RealTangentMetric F N n) (p : M × N) :
    TangentSpace (ProdRealModel E F) p →L[ℝ] TangentSpace (ProdRealModel E F) p →L[ℝ] ℝ :=
  productInnerForm (tangentMetricFiberForm g p.1) (tangentMetricFiberForm h p.2)

set_option backward.isDefEq.respectTransparency false in
private theorem productTangentInner_chart {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (h : RealTangentMetric F N n) (p q : M × N)
    (hq : q ∈ (chartAt (ModelProd E F) p).source) :
    (trivializationAt (Form (E × F)) (fun x : M × N =>
      TangentSpace (ProdRealModel E F) x →L[ℝ] TangentSpace (ProdRealModel E F) x →L[ℝ] ℝ) p
        ⟨q, productTangentInner g h q⟩).2 =
      productInnerForm (tangentMetricChartForm g p.1 q.1) (tangentMetricChartForm h p.2 q.2) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let K := I.prod J
  let P := E × F
  have hqParts : q ∈ (chartAt E p.1).source ×ˢ (chartAt F p.2).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_toPartialHomeomorph,
      PartialEquiv.prod_source] using hq
  have hq₁ : q.1 ∈ (chartAt E p.1).source := hqParts.1
  have hq₂ : q.2 ∈ (chartAt F p.2).source := hqParts.2
  let t := trivializationAt P (TangentSpace (M := M × N) K) p
  have ht : q ∈ t.baseSet := hq
  have hTriv : q ∈ (trivializationAt ℝ (Bundle.Trivial (M × N) ℝ) p).baseSet := by
    change q ∈ (univ : Set (M × N))
    trivial
  have hSymm (z : P) : t.symm q z =
      (tangentCoordChange I p.1 q.1 q.1 z.1, tangentCoordChange J p.2 q.2 q.2 z.2) := by
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) t ht,
      TangentBundle.symmL_trivializationAt_eq_core ht]
    change tangentCoordChange K p q q z = _
    rw [realProductTangentCoordChange_eq_prodMap p q q hq₁ (mem_chart_source E q.1)
      hq₂ (mem_chart_source F q.2)]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [hom_trivializationAt_apply]
  change inCoordinates P (TangentSpace K) (P →L[ℝ] ℝ)
    (fun x => TangentSpace K x →L[ℝ] Bundle.Trivial (M × N) ℝ x) p q p q
      (productTangentInner g h q) v w = _
  rw [inCoordinates_apply_eq₂ ht ht hTriv, hSymm, hSymm]
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hTriv, productTangentInner,
    productInnerForm_apply, tangentMetricChartForm_apply g p.1 q.1 hq₁,
    tangentMetricChartForm_apply h p.2 q.2 hq₂] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sum of the two factor metrics is a smooth Riemannian
metric on the native tangent bundle of the product. -/
def productRiemannianMetric {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (h : RealTangentMetric F N n) :
    ContMDiffRiemannianMetric ((𝓘(ℝ, E)).prod (𝓘(ℝ, F))) n (E × F)
      (TangentSpace (M := M × N) ((𝓘(ℝ, E)).prod (𝓘(ℝ, F)))) where
  inner := productTangentInner g h
  symm p v w := by
    let v' : E × F := v
    let w' : E × F := w
    change productInnerForm (tangentMetricFiberForm g p.1) (tangentMetricFiberForm h p.2) v' w' =
      productInnerForm (tangentMetricFiberForm g p.1) (tangentMetricFiberForm h p.2) w' v'
    simp only [productInnerForm_apply]
    exact congrArg₂ (· + ·) (g.symm p.1 v'.1 w'.1) (h.symm p.2 v'.2 w'.2)
  pos p v hv := by
    let v' : E × F := v
    change v' ≠ 0 at hv
    change 0 < productInnerForm (tangentMetricFiberForm g p.1) (tangentMetricFiberForm h p.2) v' v'
    rw [productInnerForm_apply]
    by_cases h₁ : v'.1 = 0
    · have h₂ : v'.2 ≠ 0 := fun h₂ => hv (Prod.ext h₁ h₂)
      exact add_pos_of_nonneg_of_pos (realTangentMetric_nonneg g p.1 v'.1) (h.pos p.2 v'.2 h₂)
    · exact add_pos_of_pos_of_nonneg (g.pos p.1 v'.1 h₁) (realTangentMetric_nonneg h p.2 v'.2)
  isVonNBounded p := by
    let S : Set E := {v | tangentMetricFiberForm g p.1 v v < 1}
    let T : Set F := {v | tangentMetricFiberForm h p.2 v v < 1}
    have hg : IsBounded S := (NormedSpace.isVonNBounded_iff ℝ).mp (g.isVonNBounded p.1)
    have hh : IsBounded T := (NormedSpace.isVonNBounded_iff ℝ).mp (h.isVonNBounded p.2)
    change IsVonNBounded ℝ {v : E × F |
      productInnerForm (tangentMetricFiberForm g p.1) (tangentMetricFiberForm h p.2) v v < 1}
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply (hg.prod hh).subset
    intro v hv
    change productInnerForm (tangentMetricFiberForm g p.1) (tangentMetricFiberForm h p.2) v v < 1 at hv
    rw [productInnerForm_apply] at hv
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (le_add_of_nonneg_right (realTangentMetric_nonneg h p.2 v.2)) hv
    · exact lt_of_le_of_lt (le_add_of_nonneg_left (realTangentMetric_nonneg g p.1 v.1)) hv
  contMDiff := by
    intro p
    apply (contMDiffAt_section_iff (s := productTangentInner g h) p).mpr
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, F)
    let P := E × F
    let K := I.prod J
    let g' : M × N → Form E := fun q => tangentMetricChartForm g p.1 q.1
    let h' : M × N → Form F := fun q => tangentMetricChartForm h p.2 q.2
    have hg' : ContMDiffAt K (𝓘(ℝ, Form E)) n g' p :=
      (tangentMetricChartForm_contMDiffAt g p.1).comp p contMDiffAt_fst
    have hh' : ContMDiffAt K (𝓘(ℝ, Form F)) n h' p :=
      (tangentMetricChartForm_contMDiffAt h p.2).comp p contMDiffAt_snd
    let m₁ : Form E →L[ℝ] Form P := pullbackFormLinear (ContinuousLinearMap.fst ℝ E F)
    let m₂ : Form F →L[ℝ] Form P := pullbackFormLinear (ContinuousLinearMap.snd ℝ E F)
    have h₁ : ContMDiffAt K (𝓘(ℝ, Form P)) n (m₁ ∘ g') p :=
      (show ContDiffAt ℝ n (m₁ : Form E → Form P) (g' p) from (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form E) (F := Form P) m₁).contDiffAt).comp_contMDiffAt hg'
    have h₂ : ContMDiffAt K (𝓘(ℝ, Form P)) n (m₂ ∘ h') p :=
      (show ContDiffAt ℝ n (m₂ : Form F → Form P) (h' p) from (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form F) (F := Form P) m₂).contDiffAt).comp_contMDiffAt hh'
    have hSmooth : ContMDiffAt K (𝓘(ℝ, Form P)) n (fun q => productInnerForm (g' q) (h' q)) p :=
      h₁.add h₂
    apply hSmooth.congr_of_eventuallyEq
    have hp := (chartAt (ModelProd E F) p).open_source.eventually_mem
      (mem_chart_source (ModelProd E F) p)
    filter_upwards [hp] with q hq
    exact productTangentInner_chart g h p q hq

/-- The native tangent pairing is the sum of the two factor pairings. -/
theorem productRiemannianMetric_inner_apply {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (h : RealTangentMetric F N n) (p : M × N) (u w : E × F) :
    (productRiemannianMetric g h).inner p u w = g.inner p.1 u.1 w.1 + h.inner p.2 u.2 w.2 :=
  productInnerForm_apply (E := E) (F := F) (g.inner p.1) (h.inner p.2) u w

/-- In the product atlas the two factor metric forms occupy separate
blocks, including after passing to the tangent coordinates. -/
theorem productRiemannianMetric_chartForm {n : ℕ∞ω}
    (g : RealTangentMetric E M n) (h : RealTangentMetric F N n) (p q : M × N)
    (hq : q ∈ (chartAt (ModelProd E F) p).source) (v w : E × F) :
    ((trivializationAt (Form (E × F)) (fun x : M × N =>
      TangentSpace (ProdRealModel E F) x →L[ℝ] TangentSpace (ProdRealModel E F) x →L[ℝ] ℝ) p
        ⟨q, (productRiemannianMetric g h).inner q⟩).2 v) w =
      tangentMetricChartForm g p.1 q.1 v.1 w.1 + tangentMetricChartForm h p.2 q.2 v.2 w.2 :=
  (congrArg (fun B : Form (E × F) => B v w) (productTangentInner_chart g h p q hq)).trans
    (productInnerForm_apply _ _ _ _)

end

end Uniruledness.AbelianCover
