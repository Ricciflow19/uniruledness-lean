import Uniruledness.AbelianCover.OrientHeightAdaptedChart
import Uniruledness.AbelianCover.RegularLevelManifold

/-! A regular height on an oriented manifold admits oriented
adapted height coordinates and an oriented sliced atlas. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Height (d : ℕ) := ℝ × (Fin d → ℝ)

set_option maxHeartbeats 8200000 in
/-- The coordinate charts of an oriented ambient manifold can
be adapted to a regular height with every overlap oriented.
Fixing the height gives an oriented atlas on the level. -/
theorem exists_oriented_regularLevelAtlas
    (hOrient : PositiveJacobianAtlas (J (ι → ℝ)) M)
    (f : M → ℝ) {a : ℝ} {d : ℕ} (hd : 0 < d) (hDim : Fintype.card ι = d + 1)
    (hf : ContMDiff (J (ι → ℝ)) (J ℝ) ∞ f)
    (hReg : ∀ x, f x = a → mfderiv (J (ι → ℝ)) (J ℝ) f x ≠ 0) :
    ∃ A : RegularLevelAtlas (I := ι) f a d,
      letI := A.chartedSpace
      PositiveJacobianAtlas (J (Fin d → ℝ)) {x : M // f x = a} := by
  obtain ⟨A⟩ := exists_regularLevelAtlas f a d hDim hf hReg
  let L : (ι → ℝ) ≃L[ℝ] Height d := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Height, finrank_prod, hDim]
    omega)
  let c (p : {x : M // f x = a}) := realLinearModelChart L (chartAt (ι → ℝ) p.val)
  have hC (p : {x : M // f x = a}) : p.val ∈ (c p).source := by
    rw [show (c p).source = (chartAt (ι → ℝ) p.val).source from realLinearModelChart_source _ _]
    exact mem_chart_source _ _
  have hCSm (p : {x : M // f x = a}) : ContMDiffOn (J (ι → ℝ)) (J (Height d)) ∞ (c p) (c p).source := by
    have he : (c p).source = (chartAt (ι → ℝ) p.val).source := realLinearModelChart_source _ _
    rw [he]
    exact L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hCSi (p : {x : M // f x = a}) : ContMDiffOn (J (Height d)) (J (ι → ℝ)) ∞ (c p).symm (c p).target :=
    contMDiffOn_chart_symm.comp L.symm.contDiff.contMDiff.contMDiffOn
      (fun y hy => realLinearModelChart_target L (chartAt (ι → ℝ) p.val) ▸ hy)
  have hNative (p q : {x : M // f x = a}) (x : Height d) (hx : x ∈ ((c p).symm.trans (c q)).source) :
      0 < (fderiv ℝ (c q ∘ (c p).symm) x).toLinearMap.det := by
    let : ChartedSpace (Height d) M := realLinearChartedSpace L
    have h : PositiveJacobianAtlas (J (Height d)) M :=
      positiveJacobianAtlas_realLinearChartedSpace (M := M) hOrient L
    have h' := (positiveJacobianAtlas_self_iff (E := Height d) (M := M)).mp h
    exact h' (c p) (chart_mem_atlas (Height d) p.val) (c q) (chart_mem_atlas (Height d) q.val) x hx
  choose e heCenter heSub heSm heSi heHeight hePos using fun p : {x : M // f x = a} =>
    exists_positive_height_chart_comparison hd f (c p) (A.ambient p) p.val (hC p) (A.mem_source p)
      (hCSm p) (hCSi p) (A.smooth p) (A.inverse_smooth p) (A.height_eq p)
  let A' : RegularLevelAtlas (I := ι) f a d :=
    ⟨e, heCenter, heSm, heSi, heHeight⟩
  refine ⟨A', A'.positiveJacobianAtlas_of_ambient ?_⟩
  have hOverlapDiff (C D : OpenPartialHomeomorph M (Height d))
      (hC_inv : ContMDiffOn (J (Height d)) (J (ι → ℝ)) ∞ C.symm C.target)
      (hD_sm : ContMDiffOn (J (ι → ℝ)) (J (Height d)) ∞ D D.source)
      (x : M) (hxC : x ∈ C.source) (hxD : x ∈ D.source) :
      DifferentiableAt ℝ (D ∘ C.symm) (C x) := by
    let O := (C.symm.trans D).source
    have hO : C x ∈ O := by
      change C x ∈ C.target ∧ C.symm (C x) ∈ D.source
      exact ⟨C.map_source hxC, by rwa [C.left_inv hxC]⟩
    have hSm' : ContMDiffOn (J (Height d)) (J (Height d)) ∞ (D ∘ C.symm) O :=
      hD_sm.comp (hC_inv.mono fun (_ : Height d) (hz : _ ∈ O) => hz.1) (fun _ hz => hz.2)
    have hSm : ContDiffOn ℝ ∞ (D ∘ C.symm) O := hSm'.contDiffOn
    exact (hSm.contDiffAt ((C.symm.trans D).open_source.mem_nhds hO)).differentiableAt (by simp)
  intro p q z hz
  change z ∈ (e p).target ∧ (e p).symm z ∈ (e q).source at hz
  let x := (e p).symm z
  have hxP : x ∈ (e p).source := (e p).map_target hz.1
  have hxQ : x ∈ (e q).source := hz.2
  have hxCP := heSub p hxP
  have hxCQ := heSub q hxQ
  have hx : e p x = z := (e p).right_inv hz.1
  have hCP : c p x ∈ ((c p).symm.trans (c q)).source := by
    change c p x ∈ (c p).target ∧ (c p).symm (c p x) ∈ (c q).source
    exact ⟨(c p).map_source hxCP, by rwa [(c p).left_inv hxCP]⟩
  rw [← hx]
  exact det_fderiv_chart_transition_pos_of_comparisons (c p) (c q) (e p) (e q) x hxCP hxCQ hxP
    (hOverlapDiff _ _ (hCSi p) (heSm p) x hxCP hxP)
    (hOverlapDiff _ _ (heSi p) (hCSm p) x hxP hxCP)
    (hOverlapDiff _ _ (hCSi p) (hCSm q) x hxCP hxCQ)
    (hOverlapDiff _ _ (hCSi q) (heSm q) x hxCQ hxQ)
    (hePos p x hxP) (hNative p q _ hCP) (hePos q x hxQ)

end

end Uniruledness.AbelianCover
