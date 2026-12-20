import Uniruledness.AbelianCover.NormalizationRealInvolutionChart

/-!
# The smooth real threefold inside the complex normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev Z := normalizationComplexPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ

private def realSlice (x : U) : U × U := (x, 0)

private theorem realSlice_continuous : Continuous realSlice := continuous_id.prodMk continuous_const

private theorem realSlice_contDiff : ContDiff ℝ ∞ realSlice := contDiff_id.prodMk contDiff_const

/-- Restrict a reflection chart to its real zero section. -/
def NormalizationRealInvolutionChart.fixedChart {p : F} (C : NormalizationRealInvolutionChart p.val) :
    OpenPartialHomeomorph F U := by
  classical
  let e := C.ambientChart
  let S : Set F := Subtype.val ⁻¹' e.source
  let T : Set U := realSlice ⁻¹' e.target
  have hS : IsOpen S := e.open_source.preimage continuous_subtype_val
  have hT : IsOpen T := e.open_target.preimage realSlice_continuous
  have hBack (y : U) (hy : y ∈ T) : e.symm (realSlice y) ∈ normalizationRealPoints := by
    apply (C.ambientChart_real_iff (e.map_target hy)).mpr
    change (e (e.symm (realSlice y))).2 = 0
    rw [e.right_inv hy]
    rfl
  let f (x : F) := (e x.val).1
  let g (y : U) : F := if hy : y ∈ T then ⟨e.symm (realSlice y), hBack y hy⟩ else p
  have hf (x : F) (hx : x ∈ S) : realSlice (f x) = e x.val :=
    Prod.ext rfl ((C.ambientChart_real_iff hx).mp x.property).symm
  refine
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hS
      open_target := hT
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change realSlice (f x) ∈ e.target
    rw [hf x hx]
    exact e.map_source hx
  · intro y hy
    change (g y).val ∈ e.source
    simp only [g, dite_eq_left hy]
    exact e.map_target hy
  · intro x hx
    have hF : f x ∈ T := by
      change realSlice (f x) ∈ e.target
      rw [hf x hx]
      exact e.map_source hx
    change g (f x) = x
    simp only [g, dite_eq_left hF]
    exact Subtype.ext ((congrArg e.symm (hf x hx)).trans (e.left_inv hx))
  · intro y hy
    change f (g y) = y
    simp only [f, g, dite_eq_left hy]
    rw [e.right_inv hy]
    rfl
  · exact continuous_fst.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
  · have hCont : ContinuousOn (fun y => e.symm (realSlice y)) T :=
      e.symm.continuousOn.comp realSlice_continuous.continuousOn (fun _ hy => hy)
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact hCont.congr fun y hy => by simp only [Function.comp_apply, g, dite_eq_left hy]

theorem NormalizationRealInvolutionChart.fixedChart_source {p : F} (C : NormalizationRealInvolutionChart p.val) :
    C.fixedChart.source = Subtype.val ⁻¹' C.ambientChart.source := rfl

theorem NormalizationRealInvolutionChart.fixedChart_target {p : F} (C : NormalizationRealInvolutionChart p.val) :
    C.fixedChart.target = realSlice ⁻¹' C.ambientChart.target := rfl

theorem NormalizationRealInvolutionChart.fixedChart_apply {p : F} (C : NormalizationRealInvolutionChart p.val) (x : F) :
    C.fixedChart x = (C.ambientChart x.val).1 := rfl

theorem NormalizationRealInvolutionChart.fixedChart_symm_coe {p : F} (C : NormalizationRealInvolutionChart p.val)
    (y : U) (hy : y ∈ C.fixedChart.target) :
    (C.fixedChart.symm y).val = C.ambientChart.symm (realSlice y) := by
  classical
  change y ∈ realSlice ⁻¹' C.ambientChart.target at hy
  change (if h : y ∈ realSlice ⁻¹' C.ambientChart.target then
    (⟨C.ambientChart.symm (realSlice y), _⟩ : F) else p).val = C.ambientChart.symm (realSlice y)
  simp only [dite_eq_left hy]

theorem NormalizationRealInvolutionChart.fixedChart_center_mem {p : F} (C : NormalizationRealInvolutionChart p.val) :
    p ∈ C.fixedChart.source := C.ambientChart_center_mem

/-- Use reflection charts whose differentials also intertwine the
original complex structure. -/
def normalizationRealReflectionChart (p : F) : NormalizationRealInvolutionChart p.val :=
  (normalizationRealPoint_exists_complex_involutionChart p.val p.property).choose

theorem normalizationRealReflectionChart_complex (p : F) (v : V)
    (hv : v ∈ (normalizationRealReflectionChart p).coordinates.source) (u : V) :
    fderiv ℝ (normalizationRealReflectionChart p).coordinates v (Complex.I • u) =
      (-(fderiv ℝ (normalizationRealReflectionChart p).coordinates v u).2,
        (fderiv ℝ (normalizationRealReflectionChart p).coordinates v u).1) :=
  (normalizationRealPoint_exists_complex_involutionChart p.val p.property).choose_spec v hv u

/-- The fixed set of the actual conjugation has a three-dimensional real atlas. -/
@[instance_reducible]
def normalizationRealFixedChartedSpace : ChartedSpace U F where
  atlas := range fun p => (normalizationRealReflectionChart p).fixedChart
  chartAt p := (normalizationRealReflectionChart p).fixedChart
  mem_chart_source p := (normalizationRealReflectionChart p).fixedChart_center_mem
  chart_mem_atlas p := mem_range_self p

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
/-- The smooth manifold structure comes from the ambient smooth reflection
charts, so it gives the fixed subset its inherited topology. -/
theorem normalizationRealFixedPoints_isManifold :
    letI := normalizationRealFixedChartedSpace
    IsManifold (𝓘(ℝ, U)) ∞ F := by
  let := normalizationRealFixedChartedSpace
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  let E := C.fixedChart
  let H := D.fixedChart
  intro v hv
  have hv' : v ∈ (E.symm.trans H).source := hv.1
  have hTarget : v ∈ E.target := hv'.1
  have hSource : E.symm v ∈ H.source := hv'.2
  have hBack (w : U) (hw : w ∈ E.target) : (E.symm w).val = C.ambientChart.symm (realSlice w) :=
    C.fixedChart_symm_coe w hw
  have hAmbient : realSlice v ∈ (C.ambientChart.symm.trans D.ambientChart).source := by
    refine ⟨hTarget, ?_⟩
    change C.ambientChart.symm (realSlice v) ∈ D.ambientChart.source
    rw [← hBack v hTarget]
    exact hSource
  have hT := C.ambientChart_transition_smoothAt D (realSlice v) hAmbient
  have hSmooth : ContDiffAt ℝ ∞ (fun w => (D.ambientChart (C.ambientChart.symm (realSlice w))).1) v :=
    contDiff_fst.contDiffAt.comp v (hT.comp v realSlice_contDiff.contDiffAt)
  have hNear : (fun w => (D.ambientChart (C.ambientChart.symm (realSlice w))).1) =ᶠ[𝓝 v]
      (fun w => H (E.symm w)) := by
    filter_upwards [E.open_target.eventually_mem hTarget] with w hw
    change (D.ambientChart (C.ambientChart.symm (realSlice w))).1 = (D.ambientChart (E.symm w).val).1
    rw [hBack w hw]
  exact (hSmooth.congr_of_eventuallyEq hNear.symm).contDiffWithinAt


theorem normalizationRealReflectionChart_fixed_mem_atlas (p : F) :
    letI := normalizationRealFixedChartedSpace
    (normalizationRealReflectionChart p).fixedChart ∈ atlas U F :=
  mem_range_self p

/-- The original fixed chart transition is the tangential block of
the actual complex-compatible reflection-chart transition. The
transverse block is its complex-unit image. -/
theorem normalizationRealReflectionChart_normalDerivative (p q : F) (x : U)
    (hx : x ∈ ((normalizationRealReflectionChart p).fixedChart.symm.trans
      (normalizationRealReflectionChart q).fixedChart).source) (u : U) :
    let C := normalizationRealReflectionChart p
    let D := normalizationRealReflectionChart q
    fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) (x, 0) (0, u) =
      (0, fderiv ℝ (fun y => D.fixedChart (C.fixedChart.symm y)) x u) := by
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  have hAmbient : (x, (0 : U)) ∈ (C.ambientChart.symm.trans D.ambientChart).source := by
    refine ⟨hx.1, ?_⟩
    change C.ambientChart.symm (realSlice x) ∈ D.ambientChart.source
    rw [← C.fixedChart_symm_coe x hx.1]
    exact hx.2
  have hNormal := C.ambientTransition_normalDerivative D
    (normalizationRealReflectionChart_complex p) (normalizationRealReflectionChart_complex q) x hAmbient u
  have hGerm : (fun y : U => D.fixedChart (C.fixedChart.symm y)) =ᶠ[𝓝 x]
      (fun y : U => (D.ambientChart (C.ambientChart.symm (y, 0))).1) := by
    filter_upwards [C.fixedChart.open_target.eventually_mem hx.1] with y hy
    rw [D.fixedChart_apply, C.fixedChart_symm_coe y hy]
    rfl
  change fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) (x, 0) (0, u) =
    (0, fderiv ℝ (fun y => D.fixedChart (C.fixedChart.symm y)) x u)
  rw [hGerm.fderiv_eq]
  exact hNormal

end

end Uniruledness.AbelianCover
