import Uniruledness.AbelianCover.NearIdentityHeightTubeInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The normal derivative of a transition between height
charts varies continuously with the reference height. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 2500000 in
/-- A smooth function of a height and transverse coordinate
has a continuously varying transverse derivative on the
central line. -/
theorem continuousAt_height_tube_normal_derivative
    (F : ℝ × V → V) {U : Set (ℝ × V)} (hU : IsOpen U)
    (hF : ContMDiffOn (J (V := V)) (Model V) ∞ F U)
    {t₀ : ℝ} (ht₀ : (t₀, (0 : V)) ∈ U) :
    ContinuousAt (fun t : ℝ => fderiv ℝ (fun v : V => F (t, v)) 0) t₀ := by
  have hId : ContMDiff (Model (ℝ × V)) (J (V := V)) ∞ (id : ℝ × V → ℝ × V) :=
    contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  have hCd : ContDiffOn ℝ ∞ F U :=
    (hF.comp hId.contMDiffOn (mapsTo_id _)).contDiffOn
  have hD : ContinuousAt (fderiv ℝ F) (t₀, 0) :=
    (hCd.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds ht₀)
  let L := ContinuousLinearMap.inr ℝ ℝ V
  let P (t : ℝ) : ℝ × V := (t, 0)
  have hP : ContinuousAt P t₀ := (continuous_id.prodMk continuous_const).continuousAt
  have hD' : ContinuousAt (fderiv ℝ F) (P t₀) := hD
  have hDP' : ContinuousAt (fderiv ℝ F ∘ P) t₀ := hD'.comp hP
  have hDP : ContinuousAt (fun t => (fderiv ℝ F (P t)).comp L) t₀ :=
    hDP'.clm_comp continuousAt_const
  have hEq : (fun t : ℝ => fderiv ℝ (fun v : V => F (t, v)) 0) =ᶠ[𝓝 t₀]
      fun t => (fderiv ℝ F (P t)).comp L := by
    filter_upwards [hP.preimage_mem_nhds (hU.mem_nhds ht₀)] with t ht
    have ht' : P t ∈ U := ht
    have hSmooth := (hCd.contDiffAt (hU.mem_nhds ht')).differentiableAt (by simp)
    have hInc : HasFDerivAt (fun v : V => (t, v)) L 0 := by
      have he := L.hasFDerivAt (x := (0 : V))
      have hc := he.const_add (t, (0 : V))
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v => by simp [L]))
    exact (hSmooth.hasFDerivAt.comp 0 hInc).fderiv
  exact hDP.congr hEq.symm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The normal derivative of a smooth partial chart
transition is continuous near each point where the central
line lies in the overlap. -/
theorem continuousAt_height_tube_chart_transition_normal_derivative
    (T₀ T₁ : OpenPartialHomeomorph (ℝ × V) M)
    (hT₀ : ContMDiffOn (J (V := V)) (Model E) ∞ T₀ T₀.source)
    (hTi₁ : ContMDiffOn (Model E) (J (V := V)) ∞ T₁.symm T₁.target)
    {t₀ : ℝ} (h₀ : (t₀, (0 : V)) ∈ T₀.source) (h₁ : T₀ (t₀, 0) ∈ T₁.target) :
    ContinuousAt (fun t : ℝ => fderiv ℝ (fun w : V => (T₁.symm (T₀ (t, w))).2) 0) t₀ := by
  let L := T₀.trans T₁.symm
  have hL : ContMDiffOn (J (V := V)) (J (V := V)) ∞ L L.source :=
    hTi₁.comp (hT₀.mono inter_subset_left) inter_subset_right
  exact continuousAt_height_tube_normal_derivative
    (fun z => (L z).2) L.open_source (contMDiff_snd.comp_contMDiffOn hL) ⟨h₀, h₁⟩

end

end Uniruledness.AbelianCover
