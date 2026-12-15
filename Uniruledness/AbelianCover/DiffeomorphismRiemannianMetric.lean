import Uniruledness.AbelianCover.InducedRiemannianMetric
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Pullback of smooth Riemannian metrics between different real models. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Metric (E P : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P] [IsManifold (Model E) ∞ P] :=
  ContMDiffRiemannianMetric (Model E) ∞ E (TangentSpace (M := P) (Model E))
private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

private def pullbackSection (D : M ≃ₘ^∞⟮Model E, Model F⟯ N) (G : Metric F N) (p : M) :
    TangentSpace (Model E) p →L[ℝ] TangentSpace (Model E) p →L[ℝ] ℝ :=
  letI := (tangentSpaceCastModel (I := Model E) p).isNormableSpace
  letI := (tangentSpaceCastModel (I := Model F) (D p)).isNormableSpace
  let L := mfderiv (Model E) (Model F) D p
  (G.inner (D p)).bilinearComp L L

/-- A smooth diffeomorphism is smooth in coordinates on overlapping
source and target charts. -/
theorem diffeomorphismChartMap_contDiffAt
    (D : M ≃ₘ^∞⟮Model E, Model F⟯ N) (p : M) (a : N) (q : M)
    (hq : q ∈ (chartAt E p).source) (hDq : D q ∈ (chartAt F a).source) :
    ContDiffAt ℝ ∞ (chartAt F a ∘ D ∘ (chartAt E p).symm) (chartAt E p q) := by
  let c := chartAt E p
  let b := chartAt F a
  have hC := (contMDiffOn_chart_symm (I := Model E) (n := ∞) (x := p) _ (c.map_source hq)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hq))
  have hB := (contMDiffOn_chart (I := Model F) (n := ∞) (x := a) _ hDq).contMDiffAt
    (b.open_source.mem_nhds hDq)
  have hEq : (D ∘ c.symm) (c q) = D q := congrArg D (c.left_inv hq)
  exact contMDiffAt_iff_contDiffAt.mp ((hEq.symm ▸ hB).comp (c q) ((D.contMDiff (c.symm (c q))).comp (c q) hC))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackSection_chartForm
    (D : M ≃ₘ^∞⟮Model E, Model F⟯ N) (G : Metric F N) (p q : M) (a : N)
    (hq : q ∈ (chartAt E p).source) (ha : D q ∈ (chartAt F a).source) :
    let X := fderiv ℝ (chartAt F a ∘ D ∘ (chartAt E p).symm) (chartAt E p q)
    (trivializationAt (Form E) (fun p : M => TangentSpace (Model E) p →L[ℝ] TangentSpace (Model E) p →L[ℝ] ℝ) p
      ⟨q, pullbackSection D G q⟩).2 = (tangentMetricChartForm G a (D q)).bilinearComp X X := by
  let c := chartAt E p
  let b := chartAt F a
  let T := trivializationAt E (TangentSpace (M := M) (Model E)) p
  let C : E →L[ℝ] E := mfderiv (Model E) (Model E) c.symm (c q)
  let L : E →L[ℝ] F := mfderiv (Model E) (Model F) D q
  let B : F →L[ℝ] F := mfderiv (Model F) (Model F) b (D q)
  let B' : F →L[ℝ] F := mfderiv (Model F) (Model F) b.symm (b (D q))
  have hT : T.symmL ℝ q = C := by
    rw [TangentBundle.symmL_trivializationAt hq]
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    rfl
  have hX : fderiv ℝ (b ∘ D ∘ c.symm) (c q) = B.comp (L.comp C) := by
    have hC : MDifferentiableAt (Model E) (Model E) c.symm (c q) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (c.map_source hq)
    have hL : MDifferentiableAt (Model E) (Model F) D (c.symm (c q)) :=
      (D.contMDiff _).mdifferentiableAt (by simp)
    have hB : MDifferentiableAt (Model F) (Model F) b (D (c.symm (c q))) := by
      rw [c.left_inv hq]
      exact mdifferentiableAt_atlas (chart_mem_atlas _ _) ha
    refine (mfderiv_eq_fderiv (f := b ∘ D ∘ c.symm) (x := c q)).symm.trans ?_
    rw [mfderiv_comp (c q) hB (hL.comp (c q) hC), mfderiv_comp (c q) hL hC]
    change (mfderiv (Model F) (Model F) b (D (c.symm (c q)))).comp
      ((mfderiv (Model E) (Model F) D (c.symm (c q))).comp C) = _
    rw [c.left_inv hq]
  have hBB (v : F) : B' (B v) = v := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := Model F)
      (x := a) (y := D q) (by simpa only [extChartAt_source] using ha)
    have h' : B'.comp B = ContinuousLinearMap.id ℝ F := by
      simp only [range_id, mfderivWithin_univ, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at h
      exact h
    exact congrArg (fun A : F →L[ℝ] F => A v) h'
  have hB' : tangentCoordChange (Model F) a (D q) (D q) = B' := by
    have h := TangentBundle.symmL_trivializationAt_eq_core (I := Model F) ha
    have h' := TangentBundle.symmL_trivializationAt (I := Model F) ha
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h'
    exact h.symm.trans h'
  have hBase : q ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := mem_univ _
  dsimp only
  ext v w
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hq hq hBase]
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hBase]
  change pullbackSection D G q (T.symm q v) (T.symm q w) = _
  have hTv (v : E) : T.symm q v = C v := by
    rw [← T.symmL_apply (R := ℝ) hq]
    exact congrArg (fun A : E →L[ℝ] TangentSpace (Model E) q => A v) hT
  rw [hTv v, hTv w, hX]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
  rw [tangentMetricChartForm_apply G a (D q) ha, hB', hBB, hBB]
  rfl

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 260000 in
/-- Pull back a smooth Riemannian metric along a diffeomorphism between
manifolds with possibly different real normed model spaces. -/
def diffeomorphPullbackNativeMetric (D : M ≃ₘ^∞⟮Model E, Model F⟯ N) (G : Metric F N) : Metric E M where
  inner := pullbackSection D G
  symm x v w := G.symm (D x) _ _
  pos x v hv := by
    let L := D.mfderivToContinuousLinearEquiv (by simp) x
    exact G.pos (D x) (L v) (fun h => hv (L.injective (h.trans L.map_zero.symm)))
  isVonNBounded x := by
    let L := D.mfderivToContinuousLinearEquiv (by simp) x
    apply ((G.isVonNBounded (D x)).image (L.symm : TangentSpace (Model F) (D x) →L[ℝ] TangentSpace (Model E) x)).subset
    intro v hv
    exact ⟨L v, hv, L.symm_apply_apply v⟩
  contMDiff p := by
    let a := D p
    let c := chartAt E p
    let b := chartAt F a
    let T := trivializationAt (Form E) (fun x : M => TangentSpace (Model E) x →L[ℝ] TangentSpace (Model E) x →L[ℝ] ℝ) p
    let X := b ∘ D ∘ c.symm
    have hp : p ∈ c.source := mem_chart_source E p
    have ha : a ∈ b.source := mem_chart_source F a
    have hT : p ∈ T.baseSet := by
      simp only [T, hom_trivializationAt, Bundle.Trivialization.baseSet_continuousLinearMap, Set.mem_inter_iff]
      exact ⟨hp, hp, mem_univ _⟩
    let : IsManifold (Model E) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model E) ∞ M)
    let : IsManifold (Model F) (∞ + 1) N := by simpa using (inferInstance : IsManifold (Model F) ∞ N)
    have hX : ContDiffAt ℝ ∞ X (c p) := diffeomorphismChartMap_contDiffAt D p a p hp ha
    have hF : ContMDiffAt (Model E) (Model F) ∞ (D ∘ c.symm) (c p) :=
      (D.contMDiff _).comp (c p) ((contMDiffOn_chart_symm _ (c.map_source hp)).contMDiffAt (c.open_target.mem_nhds (c.map_source hp)))
    have hQ₀ : ContMDiffAt (Model F) (Model (Form F)) ∞ (tangentMetricChartForm G a) (D (c.symm (c p))) := by
      rw [c.left_inv hp]
      exact tangentMetricChartForm_contMDiffAt_of_mem G a a ha
    have hQ : ContDiffAt ℝ ∞ (tangentMetricChartForm G a ∘ D ∘ c.symm) (c p) :=
      contMDiffAt_iff_contDiffAt.mp (hQ₀.comp (c p) hF)
    have hDX : ContDiffAt ℝ ∞ (fderiv ℝ X) (c p) := hX.fderiv_right (by simp)
    have hForm := contDiffAt_bilinearComp _ _ (c p) hQ hDX
    have hChart := (contMDiffOn_chart (I := Model E) (n := ∞) (x := p)).contMDiffAt (c.open_source.mem_nhds hp)
    apply (Bundle.Trivialization.contMDiffAt_section_iff (s := pullbackSection D G) T hT).mpr
    apply (hForm.contMDiffAt.comp p hChart).congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hp, (D.continuous.continuousAt.eventually (b.open_source.eventually_mem ha))]
      with q hq hq'
    have hEq := pullbackSection_chartForm D G p q a hq hq'
    dsimp only at hEq
    simp only [Function.comp_apply, c.left_inv hq] at hEq ⊢
    exact hEq

/-- The tangent pairing of the pullback is the target pairing of the
two transported tangent vectors. -/
theorem diffeomorphPullbackNativeMetric_inner (D : M ≃ₘ^∞⟮Model E, Model F⟯ N)
    (G : Metric F N) (p : M) (v w : TangentSpace (Model E) p) :
    (diffeomorphPullbackNativeMetric D G).inner p v w =
      G.inner (D p) (mfderiv (Model E) (Model F) D p v) (mfderiv (Model E) (Model F) D p w) := rfl

end

end Uniruledness.AbelianCover
