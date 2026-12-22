import Uniruledness.AbelianCover.NormalizationVertexCovectorPullback
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering

/-!
# Gluing holomorphic cotangent extensions from the unramified locus
-/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev A (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (A p).chart
private abbrev unramified := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

private theorem unramifiedCoordinates_dense (i : Z) :
    Dense (((c i).symm ⁻¹' unramified) ∪ (c i).targetᶜ) := by
  apply dense_iff_inter_open.mpr
  intro W hW hW₀
  by_cases hT : (W ∩ (c i).target).Nonempty
  · have hW' : IsOpen (W ∩ (c i).target) := hW.inter (c i).open_target
    have hImg : IsOpen ((c i).symm '' (W ∩ (c i).target)) :=
      (c i).symm.isOpen_image_of_subset_source hW' inter_subset_right
    obtain ⟨q, ⟨z, hz, hq⟩, hqD⟩ := normalizationComplexUnramified_dense.inter_open_nonempty _ hImg (hT.image _)
    refine ⟨z, hz.1, Or.inl ?_⟩
    change (c i).symm z ∈ unramified
    exact hq.symm ▸ hqD
  · obtain ⟨z, hz⟩ := hW₀
    exact ⟨z, hz, Or.inr (fun h => hT ⟨z, hz, h⟩)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic extensions of chart covectors from the unramified
locus glue when the original covectors satisfy the chart change law. -/
theorem normalizationCotangentSection_exists_of_unramified_extensions
    (U : Opens Z) (v : Z → V → Ω)
    (hLocal : ∀ i x, x ∈ cotangentChartDomain c U i →
      ∃ (W : Set V) (g : V → Ω), IsOpen W ∧ x ∈ W ∧ W ⊆ cotangentChartDomain c U i ∧
        DifferentiableOn ℂ g W ∧ EqOn g (v i) (W ∩ (c i).symm ⁻¹' unramified))
    (hChange : ∀ i j x, x ∈ cotangentChartDomain c U i → (c i).symm x ∈ (c j).source →
      (c i).symm x ∈ unramified →
      let T := (c i).symm.trans (c j)
      v i x = (v j (T x)).comp (fderiv ℂ T x)) :
    ∃ ω : holomorphicCotangentSections c U,
      ∀ i x, x ∈ cotangentChartDomain c U i → (c i).symm x ∈ unramified →
        holomorphicCotangentCoordinates c U ω i x = v i x := by
  let S := fun i : Z => (c i).symm ⁻¹' unramified ∪ (c i).targetᶜ
  have hExt (i : Z) : ∃ g : V → Ω, DifferentiableOn ℂ g (cotangentChartDomain c U i) ∧
      EqOn g (v i) (cotangentChartDomain c U i ∩ S i) := by
    apply exists_holomorphic_extension_of_local_dense_extensions_normed (unramifiedCoordinates_dense i)
    intro x hx
    obtain ⟨W, g, hW, hX, hSub, hg, he⟩ := hLocal i x hx
    exact ⟨W, g, hW, hX, hSub, hg, fun y hy =>
      he ⟨hy.1, hy.2.resolve_right (fun h => h (hSub hy.1).1)⟩⟩
  choose g hg hG using hExt
  have hCompat (i j : Z) (x : V) (hx : x ∈ cotangentChartDomain c U i) (hj : (c i).symm x ∈ (c j).source) :
      let T := (c i).symm.trans (c j)
      g i x = (g j (T x)).comp (fderiv ℂ T x) := by
    let T := (c i).symm.trans (c j)
    let W := cotangentChartDomain c U i ∩ T.source
    have hW : IsOpen W := (cotangentChartDomain_open c U i).inter T.open_source
    have hxW : x ∈ W := ⟨hx, hx.1, hj⟩
    have hMap : MapsTo T W (cotangentChartDomain c U j) := by
      intro y hy
      refine ⟨(c j).map_source hy.2.2, ?_⟩
      change (c j).symm (c j ((c i).symm y)) ∈ U
      have hY : (c i).symm y ∈ (c j).source := hy.2.2
      rw [(c j).left_inv hY]
      exact hy.1.2
    have hT (y : V) (hy : y ∈ W) : AnalyticAt ℂ (T : V → V) y :=
      (A i).transition_analyticAt (A j) y hy.2.1 hy.2.2
    let F := fun y => (g j (T y)).comp (fderiv ℂ T y)
    have hF : DifferentiableOn ℂ F W :=
      ((hg j).comp (fun y hy => (hT y hy).differentiableAt.differentiableWithinAt) hMap).clm_comp
        (fun y hy => (hT y hy).fderiv.differentiableAt.differentiableWithinAt)
    apply continuousOn_eqOn_of_dense_normed (unramifiedCoordinates_dense i) hW
      ((hg i).continuousOn.mono inter_subset_left) hF.continuousOn _ hxW
    intro y hy
    have hyU := hy.1.1
    have hyT := hy.1.2
    have hyD : (c i).symm y ∈ unramified := hy.2.resolve_right (fun h => h hyU.1)
    have hInv : (c j).symm (T y) = (c i).symm y := (c j).left_inv hyT.2
    have hjD : (c j).symm (T y) ∈ unramified := hInv.symm ▸ hyD
    have hI := hG i ⟨hyU, Or.inl hyD⟩
    have hJ := hG j ⟨hMap hy.1, Or.inl hjD⟩
    change g i y = (g j (T y)).comp (fderiv ℂ T y)
    rw [hI, hJ]
    exact hChange i j y hyU hyT.2 hyD
  let ω := holomorphicCotangentSectionOfCoefficients c U g hg hCompat
  refine ⟨ω, fun i x hx hxD => ?_⟩
  rw [holomorphicCotangentCoordinates_apply _ _ _ _ _ hx]
  exact hG i ⟨hx, Or.inl hxD⟩

end

end Uniruledness.AbelianCover
