import Uniruledness.AbelianCover.KahlerMetricBilinearForm
import Uniruledness.AbelianCover.RiemannianMetricFromCoordinates
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# A positive closed (1,1) form determines a native smooth metric
-/

namespace Uniruledness.AbelianCover

open Bornology Bundle ContinuousAlternatingMap ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private abbrev preferredDerivative (p q : M) (x : E) := fderiv ℂ ((chartAt E p).symm.trans (chartAt E q)) x
local notation "c" => (chartAt E : M → OpenPartialHomeomorph M E)
local notation "A" => (preferredDerivative (E := E) (M := M))
private abbrev T (p : M) := TangentSpace 𝓘(ℝ,E) p
private abbrev Form := E →L[ℝ] E →L[ℝ] ℝ
private abbrev Metric := ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (T (E := E) (M := M))

private def chartKahlerTangentSection (η : closedChartTwoForms c A) (p q : M) :
    T (E := E) q →L[ℝ] T (E := E) q →L[ℝ] ℝ :=
  letI : IsNormableSpace ℝ (T (E := E) q) := (tangentSpaceCastModel (I := 𝓘(ℝ,E)) q).isNormableSpace
  let t := trivializationAt E (T (E := E) (M := M)) p
  let L := t.continuousLinearMapAt ℝ q
  (kahlerMetricBilinearFormMap (η.val p (c p q))).bilinearComp L L

private theorem chartKahlerTangentSection_chartForm
    (η : closedChartTwoForms c A) (p q : M) (hq : q ∈ (c p).source) :
    (trivializationAt (Form (E := E)) (fun x : M => T (E := E) x →L[ℝ] T (E := E) x →L[ℝ] ℝ) p
      ⟨q, chartKahlerTangentSection η p q⟩).2 = kahlerMetricBilinearFormMap (η.val p (c p q)) := by
  let t := trivializationAt E (T (E := E) (M := M)) p
  have ht : q ∈ t.baseSet := hq
  have hTriv : q ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by
    change q ∈ (univ : Set M)
    trivial
  ext v w
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ ht ht hTriv]
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hTriv]
  change chartKahlerTangentSection η p q (t.symm q v) (t.symm q w) = _
  rw [← t.symmL_apply (R := ℝ) ht, ← t.symmL_apply (R := ℝ) ht]
  change kahlerMetricBilinearFormMap (η.val p (c p q))
    (t.continuousLinearMapAt ℝ q (t.symmL ℝ q v)) (t.continuousLinearMapAt ℝ q (t.symmL ℝ q w)) = _
  rw [t.continuousLinearMapAt_symmL ht, t.continuousLinearMapAt_symmL ht]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem chartKahlerTangentSection_agree
    (hT : ∀ i j : M, ∀ x ∈ ((c i).symm.trans (c j)).source,
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (η : closedChartTwoForms c A) (i j q : M) (hi : q ∈ (c i).source) (hj : q ∈ (c j).source) :
    chartKahlerTangentSection η i q = chartKahlerTangentSection η j q := by
  let ti := trivializationAt E (T (E := E) (M := M)) i
  let tj := trivializationAt E (T (E := E) (M := M)) j
  let L := tangentCoordChange 𝓘(ℝ,E) i j q
  let x := c i q
  let F := (c i).symm.trans (c j)
  have hx : x ∈ F.source := ⟨(c i).map_source hi, by change (c i).symm (c i q) ∈ (c j).source; rwa [(c i).left_inv hi]⟩
  have hFx : F x = c j q := congrArg (c j) ((c i).left_inv hi)
  have hSource : q ∈ (extChartAt 𝓘(ℝ,E) i).source ∩ (extChartAt 𝓘(ℝ,E) j).source := by
    simpa only [extChartAt_source] using show q ∈ (c i).source ∩ (c j).source from ⟨hi,hj⟩
  have hD := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ,E)) hSource
  rw [show Set.range (𝓘(ℝ,E)) = univ by simp [modelWithCornersSelf_coe, Set.range_id],
    hasFDerivWithinAt_univ] at hD
  have hD' : HasFDerivAt (F : E → E) L x := hD
  have hC : (A i j x).restrictScalars ℝ = L :=
    ((hT i j x hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv.symm.trans hD'.fderiv
  have hTriv (u : T (E := E) q) : L (ti.continuousLinearMapAt ℝ q u) = tj.continuousLinearMapAt ℝ q u := by
    rw [show ti.continuousLinearMapAt ℝ q = tangentCoordChange 𝓘(ℝ,E) q i q from
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hi,
      show tj.continuousLinearMapAt ℝ q = tangentCoordChange 𝓘(ℝ,E) q j q from
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hj]
    apply tangentCoordChange_comp
    rw [extChartAt_source, extChartAt_source, extChartAt_source]
    exact ⟨⟨mem_chart_source _ _,hi⟩,hj⟩
  have hCompat := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) i j x hx
  change η.val i x = (η.val j (F x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) at hCompat
  rw [hFx] at hCompat
  ext u v
  change kahlerMetricBilinearFormMap (η.val i x) (ti.continuousLinearMapAt ℝ q u) (ti.continuousLinearMapAt ℝ q v) =
    kahlerMetricBilinearFormMap (η.val j (c j q)) (tj.continuousLinearMapAt ℝ q u) (tj.continuousLinearMapAt ℝ q v)
  rw [hCompat, kahlerMetricBilinearFormMap_pullback]
  change kahlerMetricBilinearFormMap (η.val j (c j q))
    (((A i j x).restrictScalars ℝ) (ti.continuousLinearMapAt ℝ q u))
    (((A i j x).restrictScalars ℝ) (ti.continuousLinearMapAt ℝ q v)) = _
  rw [hC,hTriv,hTriv]

set_option maxHeartbeats 4000000 in
private theorem chartKahlerTangentSection_smooth
    (η : closedChartTwoForms c A) (p q : M) (hq : q ∈ (c p).source) :
    ContMDiffAt 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,Form (E := E))) ∞
      (fun x => TotalSpace.mk' (Form (E := E)) x (chartKahlerTangentSection η p x)) q := by
  letI : IsManifold 𝓘(ℝ,E) (∞ + 1) M := inferInstanceAs (IsManifold 𝓘(ℝ,E) ∞ M)
  letI : ContMDiffVectorBundle ∞ E (T (E := E) (M := M)) 𝓘(ℝ,E) := TangentBundle.contMDiffVectorBundle
  let t := trivializationAt (Form (E := E)) (fun x : M => T (E := E) x →L[ℝ] T (E := E) x →L[ℝ] ℝ) p
  have ht : q ∈ t.baseSet := by
    simp only [t, hom_trivializationAt, Bundle.Trivialization.baseSet_continuousLinearMap, Set.mem_inter_iff]
    exact ⟨hq,hq,Set.mem_univ _⟩
  apply (Bundle.Trivialization.contMDiffAt_section_iff (s := chartKahlerTangentSection η p) t ht).mpr
  have hChart : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (c p) q :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := p) q hq).contMDiffAt ((c p).open_source.mem_nhds hq)
  have hForm : ContDiffAt ℝ ∞ (η.val p) (c p q) :=
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) p).contDiffAt
      ((c p).open_target.mem_nhds ((c p).map_source hq))
  let B : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := kahlerMetricBilinearFormMap
  have hB : ContDiff ℝ ∞ (B : (E [⋀^Fin 2]→L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) B
  have hQ : ContDiffAt ℝ ∞ (fun x => kahlerMetricBilinearFormMap (η.val p x)) (c p q) :=
    hB.contDiffAt.comp _ hForm
  apply (hQ.contMDiffAt.comp q hChart).congr_of_eventuallyEq
  filter_upwards [(c p).open_source.eventually_mem hq] with x hx
  exact chartKahlerTangentSection_chartForm η p x hx

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem chartKahlerTangentSection_positive
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (hP : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x))
    (p q : M) (hq : q ∈ (c p).source) :
    (∀ u v, chartKahlerTangentSection η p q u v = chartKahlerTangentSection η p q v u) ∧
    (∀ u, u ≠ 0 → 0 < chartKahlerTangentSection η p q u u) ∧
    IsVonNBounded ℝ {v | chartKahlerTangentSection η p q v v < 1} := by
  let t := trivializationAt E (T (E := E) (M := M)) p
  let L := t.continuousLinearMapAt ℝ q
  let Q := kahlerMetricBilinearFormMap (η.val p (c p q))
  have ht : q ∈ t.baseSet := hq
  have hT : c p q ∈ (c p).target := (c p).map_source hq
  have hQ (v : E) (hv : v ≠ 0) : 0 < Q v v := by
    rw [show Q v v = η.val p (c p q) ![v,Complex.I • v] from kahlerMetricBilinearFormMap_apply _ _ _]
    exact hP p (c p q) hT v hv
  refine ⟨?_,?_,?_⟩
  · intro u v
    exact kahlerMetricBilinearFormMap_symm _ (hJ p (c p q) hT) (L u) (L v)
  · intro u hu
    apply hQ
    intro hLu
    change L u = 0 at hLu
    apply hu
    calc
      u = t.symmL ℝ q (L u) := (t.symmL_continuousLinearMapAt ht u).symm
      _ = 0 := by rw [hLu,_root_.map_zero]
  · apply ((isVonNBounded_of_positiveBilinearForm Q hQ).image (t.symmL ℝ q)).subset
    intro v hv
    exact ⟨L v,hv,t.symmL_continuousLinearMapAt ht v⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every compatible closed positive (1,1) form gives a smooth metric on
the actual tangent bundle, with its prescribed bilinear tensor in all
preferred complex charts. -/
theorem exists_nativeKahlerMetric_of_chartForm
    (hT : ∀ i j : M, ∀ x ∈ ((c i).symm.trans (c j)).source,
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (hP : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x)) :
    ∃ G : Metric (E := E) (M := M),
      ∀ p x, x ∈ (c p).target →
        tangentMetricChartForm G p ((c p).symm x) = kahlerMetricBilinearFormMap (η.val p x) := by
  let U (p : M) := (c p).source
  have hPos (p q : M) (hq : q ∈ U p) := chartKahlerTangentSection_positive η hJ hP p q hq
  obtain ⟨G,hG⟩ := exists_contMDiffRiemannianMetric_of_openCover U
    (fun p => (c p).open_source) (fun q => ⟨q,mem_chart_source _ _⟩) (chartKahlerTangentSection η)
    (fun i j q hi hj => chartKahlerTangentSection_agree hT η i j q hi hj)
    (fun i q hq => (hPos i q hq).1) (fun i q hq => (hPos i q hq).2.1)
    (fun i q hq => (hPos i q hq).2.2) (fun i q hq => chartKahlerTangentSection_smooth η i q hq)
  refine ⟨G,?_⟩
  intro p x hx
  let q := (c p).symm x
  have hq : q ∈ (c p).source := (c p).map_target hx
  unfold tangentMetricChartForm
  change (trivializationAt (Form (E := E)) (fun y : M => T (E := E) y →L[ℝ] T (E := E) y →L[ℝ] ℝ) p
    ⟨q,G.inner q⟩).2 = _
  rw [hG p q hq,chartKahlerTangentSection_chartForm η p q hq,(c p).right_inv hx]

end

end Uniruledness.AbelianCover
