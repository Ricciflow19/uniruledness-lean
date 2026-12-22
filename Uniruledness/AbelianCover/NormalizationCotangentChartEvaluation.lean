import Uniruledness.AbelianCover.NormalizationCotangentQuotientTransport

/-!
# Linear evaluation of actual analytic covectors in auxiliary charts
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart

private theorem chosenChart_mem (q : Z) : q ∈ (c q).source :=
  (normalizationComplexPoint_has_analyticChart q).choose_spec

private theorem auxiliary_target_mem (A : NormalizationComplexAnalyticChart) (U : Opens Z) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U) :
    let q := A.chart.symm x
    c q q ∈ cotangentChartDomain c U q := by
  let q := A.chart.symm x
  refine ⟨(c q).map_source (chosenChart_mem q), ?_⟩
  change (c q).symm (c q q) ∈ U
  rw [(c q).left_inv (chosenChart_mem q)]
  exact hx.2

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at a point of an auxiliary chart is complex-linear in
the actual holomorphic cotangent section. -/
def normalizationAnalyticCotangentChartEvaluation (A : NormalizationComplexAnalyticChart)
    (U : Opens Z) (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U) :
    holomorphicCotangentSections c U →ₗ[ℂ] Ω where
  toFun ω :=
    let q := A.chart.symm x
    let T := A.chart.symm.trans (c q)
    (ω.val q ⟨T x, auxiliary_target_mem A U x hx⟩).comp (fderiv ℂ T x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem normalizationAnalyticCotangentChartEvaluation_apply
    (A : NormalizationComplexAnalyticChart) (U : Opens Z) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U) (ω : holomorphicCotangentSections c U) :
    normalizationAnalyticCotangentChartEvaluation A U x hx ω =
      normalizationAnalyticCotangentChartCoordinates A U ω x := by
  let q := A.chart.symm x
  let T := A.chart.symm.trans (c q)
  change (ω.val q ⟨T x, auxiliary_target_mem A U x hx⟩).comp (fderiv ℂ T x) =
    (holomorphicCotangentCoordinates c U ω q (T x)).comp (fderiv ℂ T x)
  have hT : T x ∈ cotangentChartDomain c U q := auxiliary_target_mem A U x hx
  exact congrArg (fun p : Ω => p.comp (fderiv ℂ T x))
    (holomorphicCotangentCoordinates_apply c U ω q (T x) hT).symm

/-- Evaluation commutes with restricting the open set. -/
theorem normalizationAnalyticCotangentChartEvaluation_restrict
    (A : NormalizationComplexAnalyticChart) {U W : Opens Z} (h : U ≤ W)
    (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U)
    (ω : holomorphicCotangentSections c W) :
    normalizationAnalyticCotangentChartEvaluation A U x hx (holomorphicCotangentRestrict c h ω) =
      normalizationAnalyticCotangentChartEvaluation A W x ⟨hx.1, h hx.2⟩ ω := rfl

/-- Two holomorphic sections agree if their coefficients agree
at the points of a dense subset of their open set. -/
theorem normalizationAnalyticCotangentSection_eq_of_dense
    (U : Opens Z) (D : Set Z) (hD : Dense D) (ω η : holomorphicCotangentSections c U)
    (h : ∀ i x, x ∈ cotangentChartDomain c U i → (c i).symm x ∈ D →
      holomorphicCotangentCoordinates c U ω i x = holomorphicCotangentCoordinates c U η i x) :
    ω = η := by
  apply Subtype.ext
  funext i x
  have hDense : Dense ((c i).symm ⁻¹' D ∪ (c i).targetᶜ) := by
    apply dense_iff_inter_open.mpr
    intro W hW hW₀
    by_cases hT : (W ∩ (c i).target).Nonempty
    · have hW' : IsOpen (W ∩ (c i).target) := hW.inter (c i).open_target
      have hImg : IsOpen ((c i).symm '' (W ∩ (c i).target)) :=
        (c i).symm.isOpen_image_of_subset_source hW' inter_subset_right
      obtain ⟨q, ⟨z, hz, hq⟩, hqD⟩ := hD.inter_open_nonempty _ hImg (hT.image _)
      refine ⟨z, hz.1, Or.inl ?_⟩
      change (c i).symm z ∈ D
      exact hq.symm ▸ hqD
    · obtain ⟨z, hz⟩ := hW₀
      exact ⟨z, hz, Or.inr (fun h => hT ⟨z, hz, h⟩)⟩
  have he := continuousOn_eqOn_of_dense_normed hDense (cotangentChartDomain_open c U i)
    (holomorphicCotangentCoordinates_differentiableOn c U ω i).continuousOn
    (holomorphicCotangentCoordinates_differentiableOn c U η i).continuousOn
    (fun y hy => h i y hy.1 (hy.2.resolve_right (fun h => h hy.1.1))) x.property
  rw [holomorphicCotangentCoordinates_apply _ _ _ _ _ x.property,
    holomorphicCotangentCoordinates_apply _ _ _ _ _ x.property] at he
  exact he

end

end Uniruledness.AbelianCover
