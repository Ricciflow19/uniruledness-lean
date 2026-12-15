import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates
import Uniruledness.AbelianCover.RiemannianMetricFromCoordinates
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Transport of native positive scalar curvature by a smooth diffeomorphism. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u v

variable {I J : Type u} {M N : Type v} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [TopologicalSpace N] [ChartedSpace (J → ℝ) N] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]

private abbrev V (I : Type u) := I → ℝ
private abbrev Model (I : Type u) [Fintype I] := 𝓘(ℝ, V I)
private abbrev Metric (P : Type v) [TopologicalSpace P] [ChartedSpace (V I) P]
    [IsManifold (Model I) ∞ P] :=
  ContMDiffRiemannianMetric (Model I) ∞ (V I) (TangentSpace (M := P) (Model I))

private def diffeomorphPullbackSection
    (f : M ≃ₘ^∞⟮Model I, Model J⟯ N) (G : Metric (I := J) N) (x : M) :
    TangentSpace (Model I) x →L[ℝ] TangentSpace (Model I) x →L[ℝ] ℝ :=
  letI := (tangentSpaceCastModel (I := Model I) x).isNormableSpace
  letI := (tangentSpaceCastModel (I := Model J) (f x)).isNormableSpace
  let D := mfderiv (Model I) (Model J) f x
  (G.inner (f x)).bilinearComp D D

omit [DecidableEq I] [DecidableEq J] in
private theorem diffeomorphChart_contDiffAt (f : M ≃ₘ^∞⟮Model I, Model J⟯ N)
    (p q : M) (a : N) (hq : q ∈ (chartAt (V I) p).source) (ha : f q ∈ (chartAt (V J) a).source) :
    ContDiffAt ℝ ∞ (chartAt (V J) a ∘ f ∘ (chartAt (V I) p).symm) (chartAt (V I) p q) := by
  let c := chartAt (V I) p
  let d := chartAt (V J) a
  let z := c q
  have hz : z ∈ c.target := c.map_source hq
  have hc : ContMDiffAt (Model I) (Model I) ∞ c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have hd : ContMDiffAt (Model J) (Model J) ∞ d (f q) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds ha)
  have hf : ContMDiffAt (Model I) (Model J) ∞ f (c.symm z) := f.contMDiff _
  exact contMDiffAt_iff_contDiffAt.mp (((c.left_inv hq).symm ▸ hd).comp z (hf.comp z hc))

set_option maxHeartbeats 3300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem diffeomorphPullbackSection_eq (f : M ≃ₘ^∞⟮Model I, Model J⟯ N)
    (G : Metric (I := J) N) (p q : M) (a : N)
    (hq : q ∈ (chartAt (V I) p).source) (ha : f q ∈ (chartAt (V J) a).source) :
    diffeomorphPullbackSection f G q = coordinateMetricTangentSection p
      (coordinateMetricPullback (riemannianPreferredChartMatrix G a)
        (chartAt (V J) a ∘ f ∘ (chartAt (V I) p).symm)) q := by
  let c := chartAt (V I) p
  let d := chartAt (V J) a
  let z := c q
  let F := d ∘ f ∘ c.symm
  let B : V I →L[ℝ] V J := mfderiv (Model I) (Model J) f q
  let C : V I →L[ℝ] V I := mfderiv (Model I) (Model I) c q
  let C' : V I →L[ℝ] V I := mfderiv (Model I) (Model I) c.symm z
  let A : V J →L[ℝ] V J := mfderiv (Model J) (Model J) d (f q)
  let A' : V J →L[ℝ] V J := mfderiv (Model J) (Model J) d.symm (d (f q))
  have hq' : z ∈ c.target := c.map_source hq
  have hcz : c.symm z = q := c.left_inv hq
  have hD : fderiv ℝ F z = A.comp (B.comp C') := by
    have hc : MDifferentiableAt (Model I) (Model I) c.symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hq'
    have hf : MDifferentiableAt (Model I) (Model J) f (c.symm z) := (f.contMDiff _).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt (Model J) (Model J) d (f (c.symm z)) := by
      rw [hcz]
      exact mdifferentiableAt_atlas (chart_mem_atlas _ _) ha
    refine (mfderiv_eq_fderiv (f := F) (x := z)).symm.trans ?_
    change mfderiv (Model I) (Model J) (d ∘ f ∘ c.symm) z = _
    rw [mfderiv_comp z hd (hf.comp z hc), mfderiv_comp z hf hc]
    change (mfderiv (Model J) (Model J) d (f (c.symm z))).comp
      ((mfderiv (Model I) (Model J) f (c.symm z)).comp C') = _
    rw [hcz]
  have hCC (v : V I) : C' (C v) = v := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := Model I)
      (x := p) (y := q) (by simpa only [extChartAt_source] using hq)
    have h' : C'.comp C = ContinuousLinearMap.id ℝ (V I) := by
      simp only [range_id, mfderivWithin_univ, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at h
      exact h
    exact congrArg (fun L : V I →L[ℝ] V I => L v) h'
  have hAA (v : V J) : A' (A v) = v := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := Model J)
      (x := a) (y := f q) (by simpa only [extChartAt_source] using ha)
    have h' : A'.comp A = ContinuousLinearMap.id ℝ (V J) := by
      simp only [range_id, mfderivWithin_univ, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at h
      exact h
    exact congrArg (fun L : V J →L[ℝ] V J => L v) h'
  have hTriv : (trivializationAt (V I) (TangentSpace (M := M) (Model I)) p).continuousLinearMapAt ℝ q = C := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using
      TangentBundle.continuousLinearMapAt_trivializationAt (I := Model I) hq
  have hF : F z = d (f q) := congrArg (d ∘ f) hcz
  ext v w
  change G.inner (f q) (B v) (B w) = coordinateMetricBilinearForm
    (coordinateMetricPullback (riemannianPreferredChartMatrix G a) F z)
      (((trivializationAt (V I) (TangentSpace (M := M) (Model I)) p).continuousLinearMapAt ℝ q) v)
      (((trivializationAt (V I) (TangentSpace (M := M) (Model I)) p).continuousLinearMapAt ℝ q) w)
  rw [hTriv, coordinateMetricBilinearForm_apply, coordinateMetricPullback_pair, hD, hF]
  simp only [ContinuousLinearMap.comp_apply]
  rw [realMetricCoordinateMatrix_pair_chartInverse G a _ _ _ (d.map_source ha)]
  change G.inner (f q) (B v) (B w) = G.inner (d.symm (d (f q))) (A' (A (B (C' (C v))))) (A' (A (B (C' (C w)))))
  rw [show d.symm (d (f q)) = f q from d.left_inv ha, hCC, hCC, hAA, hAA]

set_option maxHeartbeats 3100000 in
/-- Pull back a native Riemannian metric along a smooth diffeomorphism. -/
def diffeomorphPullbackRiemannianMetric
    (f : M ≃ₘ^∞⟮Model I, Model J⟯ N) (G : Metric (I := J) N) : Metric (I := I) M where
  inner := diffeomorphPullbackSection f G
  symm x v w := G.symm (f x) _ _
  pos x v hv := by
    let L := f.mfderivToContinuousLinearEquiv (by simp) x
    exact G.pos (f x) (L v) (fun h => hv (L.injective (h.trans L.map_zero.symm)))
  isVonNBounded x := by
    let L := f.mfderivToContinuousLinearEquiv (by simp) x
    apply ((G.isVonNBounded (f x)).image (L.symm : TangentSpace (Model J) (f x) →L[ℝ] TangentSpace (Model I) x)).subset
    intro v hv
    exact ⟨L v, hv, L.symm_apply_apply v⟩
  contMDiff p := by
    let a := f p
    let c := chartAt (V I) p
    let d := chartAt (V J) a
    let F := d ∘ f ∘ c.symm
    let g := riemannianPreferredChartMatrix G a
    have hp : p ∈ c.source := mem_chart_source _ _
    have ha : f p ∈ d.source := mem_chart_source _ _
    have hF : F (c p) = d (f p) := congrArg (d ∘ f) (c.left_inv hp)
    let : IsManifold (Model I) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model I) ∞ M)
    let : IsManifold (Model J) (∞ + 1) N := by simpa using (inferInstance : IsManifold (Model J) ∞ N)
    have hg (i j : J) : ContDiffAt ℝ ∞ (fun y => g y i j) (F (c p)) := by
      rw [hF]
      exact riemannianMetricCoordinateMatrix_contDiffAt G a (ContinuousLinearEquiv.refl ℝ (V J)) _
        (d.map_source ha) i j
    have h := coordinateMetricTangentSection_contMDiffAt p p (coordinateMetricPullback g F) hp
      (fun i j => coordinateMetricPullback_contDiffAt g F (c p) (by simpa using diffeomorphChart_contDiffAt f p p a hp ha) hg i j)
    apply h.congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hp, (f.continuous.continuousAt.eventually (d.open_source.eventually_mem ha))]
      with q hq hq'
    exact congrArg (TotalSpace.mk' (V I →L[ℝ] V I →L[ℝ] ℝ) q) (diffeomorphPullbackSection_eq f G p q a hq hq')

set_option maxHeartbeats 3200000 in
/-- The pullback by a smooth diffeomorphism preserves positive scalar
curvature at corresponding points. -/
theorem diffeomorphPullbackRiemannianMetric_positive
    (f : M ≃ₘ^∞⟮Model I, Model J⟯ N) (G : Metric (I := J) N) (p : M)
    (hG : positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G (f p)) (chartAt (V J) (f p) (f p))) :
    positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix (diffeomorphPullbackRiemannianMetric f G) p)
      (chartAt (V I) p p) := by
  let a := f p
  let c := chartAt (V I) p
  let d := chartAt (V J) a
  let x := c p
  let F := d ∘ f ∘ c.symm
  let g := riemannianPreferredChartMatrix G a
  let G₀ := diffeomorphPullbackRiemannianMetric f G
  have hp : p ∈ c.source := mem_chart_source _ _
  have ha : f p ∈ d.source := mem_chart_source _ _
  have hx : x ∈ c.target := c.map_source hp
  have hFx : F x = d (f p) := congrArg (d ∘ f) (c.left_inv hp)
  have hN : (f ∘ c.symm) x = f p := congrArg f (c.left_inv hp)
  have hNear : ∀ᶠ z in 𝓝 x, f (c.symm z) ∈ d.source :=
    (f.continuous.continuousAt.comp (c.symm.continuousAt hx)).eventually
      (hN.symm ▸ d.open_source.eventually_mem ha)
  have hMetric : riemannianPreferredChartMatrix G₀ p =ᶠ[𝓝 x] coordinateMetricPullback g F := by
    filter_upwards [c.open_target.eventually_mem hx, hNear] with z hz hz'
    exact riemannianPreferredChartMatrix_pullback_of_tangent_isometry G₀ G f p a z hz hz'
      ((f.contMDiff _).mdifferentiableAt (by simp)) (fun _ _ => rfl)
  have hF : ContDiffAt ℝ ∞ F x := diffeomorphChart_contDiffAt f p p a hp ha
  have hPD := riemannianMetricCoordinateMatrix_posDef G₀ p (ContinuousLinearEquiv.refl ℝ (V I)) x hx
  have hDet : IsUnit (coordinateMetricPullback g F x).det :=
    hMetric.self_of_nhds ▸ (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hDim : Fintype.card I = Fintype.card J := by
    have h := (f.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv.finrank_eq
    change Module.finrank ℝ (V I) = Module.finrank ℝ (V J) at h
    simpa only [Module.finrank_fintype_fun_eq_card] using h
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_equiv_of_coordinateMetricPullback_isUnit_det g F x hDim
    (hF.differentiableAt (by simp)) hDet
  have hSymm : ∀ᶠ z in 𝓝 (F x), ∀ i j, g z i j = g z j i := by
    have hIn : F x ∈ d.target := hFx.symm ▸ d.map_source ha
    filter_upwards [d.open_target.eventually_mem hIn] with z hz
    intro i j
    have hGz := riemannianMetricCoordinateMatrix_posDef G a (ContinuousLinearEquiv.refl ℝ (V J)) z hz
    change riemannianPreferredChartMatrix G a z i j = riemannianPreferredChartMatrix G a z j i
    simpa only [riemannianPreferredChartMatrix, Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hGz.isHermitian.eq j) i
  exact (positiveSmoothCoordinateMetricAt_congr hMetric).mpr
    (positiveSmoothCoordinateMetricAt_pullback g F x L hL hF (hFx.symm ▸ hG) hSymm)

end

end Uniruledness.AbelianCover
