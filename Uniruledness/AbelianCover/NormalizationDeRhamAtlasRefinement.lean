import Uniruledness.AbelianCover.AtlasKahlerClassChartChange
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas

/-!
# Comparing ordinary de Rham classes with refinements of the normalization atlas
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

private abbrev ordinary (q : M) := (normalizationComplexPoint_has_analyticChart q).choose
private abbrev c (q : M) := (ordinary q).chart

private theorem ordinary_cover (q : M) : q ∈ (c q).source :=
  (normalizationComplexPoint_has_analyticChart q).choose_spec

private theorem ordinary_analyticAt (i j : M) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (c j)) x :=
  (ordinary i).transition_analyticAt (ordinary j) x hx.1 hx.2

variable {T : Type*} (A : T → NormalizationComplexAnalyticChart)
  (hCover : ∀ q : M, ∃ j, q ∈ (A j).chart.source)

private abbrev d (j : T) := (A j).chart

private theorem refined_analyticAt (i j : T) (x : V) (hx : x ∈ ((d A i).symm.trans (d A j)).source) :
    AnalyticAt ℂ ((d A i).symm.trans (d A j)) x :=
  (A i).transition_analyticAt (A j) x hx.1 hx.2

private theorem ordinary_to_refined_analyticAt (i : M) (j : T) (x : V)
    (hx : x ∈ ((c i).symm.trans (d A j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (d A j)) x :=
  (ordinary i).transition_analyticAt (A j) x hx.1 hx.2

private theorem refined_to_ordinary_analyticAt (i : T) (j : M) (x : V)
    (hx : x ∈ ((d A i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((d A i).symm.trans (c j)) x :=
  (A i).transition_analyticAt (ordinary j) x hx.1 hx.2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary normalization atlas and any analytic refinement give
isomorphic real degree-two de Rham spaces. -/
def normalizationDeRhamEquiv_refinedAtlas :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c) ≃ₗ[ℝ]
      AtlasDeRhamTwo (d A) (holomorphicAtlasDerivative (d A)) := by
  let k (q : M) := (hCover q).choose
  have hk (q : M) : q ∈ (d A (k q)).source := (hCover q).choose_spec
  let toRefinement := atlasDeRhamTwo_change (s := id) (refined_analyticAt A) ordinary_analyticAt
    (refined_to_ordinary_analyticAt A) ordinary_cover
  let toOrdinary := atlasDeRhamTwo_change (s := k) ordinary_analyticAt (refined_analyticAt A)
    (ordinary_to_refined_analyticAt A) hk
  refine LinearEquiv.ofLinearMap toRefinement toOrdinary ?_ ?_
  · apply LinearMap.ext
    intro a
    exact atlasDeRhamTwo_change_roundTrip (s := id) (t := k) (refined_analyticAt A)
      ordinary_analyticAt (refined_to_ordinary_analyticAt A) ordinary_cover (ordinary_to_refined_analyticAt A) hk a
  · apply LinearMap.ext
    intro a
    exact atlasDeRhamTwo_change_roundTrip (s := k) (t := id) ordinary_analyticAt
      (refined_analyticAt A) (ordinary_to_refined_analyticAt A) hk (refined_to_ordinary_analyticAt A) ordinary_cover a

/-- Express a closed two-form of an analytic refinement in the ordinary charts. -/
def normalizationClosedTwoForm_toOrdinary :
    closedChartTwoForms (d A) (holomorphicAtlasDerivative (d A)) →ₗ[ℝ]
      closedChartTwoForms c (holomorphicAtlasDerivative c) :=
  closedChartTwoForms_change ordinary_analyticAt (refined_analyticAt A) (ordinary_to_refined_analyticAt A)
    (fun q => (hCover q).choose_spec)

/-- Changing the representative or changing its de Rham class gives the same ordinary class. -/
theorem normalizationDeRhamEquiv_refinedAtlas_symm_mk
    (η : closedChartTwoForms (d A) (holomorphicAtlasDerivative (d A))) :
    (normalizationDeRhamEquiv_refinedAtlas A hCover).symm (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (normalizationClosedTwoForm_toOrdinary A hCover η) := rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The representative obtained in the ordinary atlas satisfies the same
overlap formula with each chart of the refinement. -/
theorem normalizationClosedTwoForm_toOrdinary_apply
    (η : closedChartTwoForms (d A) (holomorphicAtlasDerivative (d A)))
    (i : M) (j : T) (x : V) (hx : x ∈ ((c i).symm.trans (d A j)).source) :
    let P := (c i).symm.trans (d A j)
    (normalizationClosedTwoForm_toOrdinary A hCover η).val i x =
      (η.val j (P x)).compContinuousLinearMap (fderiv ℝ (P : V → V) x) := by
  exact (atlasChartForm_change_eventuallyEq (refined_analyticAt A) (ordinary_to_refined_analyticAt A)
    (fun q => (hCover q).choose_spec) (closedChartTwoForms_compatible η) i j x hx).eq_of_nhds

set_option backward.isDefEq.respectTransparency false in
/-- A Kähler class remains Kähler in any covering analytic refinement. -/
theorem normalizationDeRhamEquiv_refinedAtlas_mem_kahler
    {a : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)}
    (ha : a ∈ kahlerChartClasses c (holomorphicAtlasDerivative c)) :
    normalizationDeRhamEquiv_refinedAtlas A hCover a ∈
      kahlerChartClasses (d A) (holomorphicAtlasDerivative (d A)) := by
  exact atlasDeRhamTwo_change_mem_kahler (s := id) (refined_analyticAt A) ordinary_analyticAt
    (refined_to_ordinary_analyticAt A) ordinary_cover (ordinary_to_refined_analyticAt A) ha

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic real (1,1) subspace is preserved by refinement of the normalization atlas. -/
def normalizationRealOneOneEquiv_refinedAtlas :
    realOneOneChartClasses c (holomorphicAtlasDerivative c) ≃ₗ[ℝ]
      realOneOneChartClasses (d A) (holomorphicAtlasDerivative (d A)) := by
  let e := normalizationDeRhamEquiv_refinedAtlas A hCover
  let k (q : M) := (hCover q).choose
  have hk (q : M) : q ∈ (d A (k q)).source := (hCover q).choose_spec
  let F := (e.toLinearMap.comp (realOneOneChartClasses c (holomorphicAtlasDerivative c)).subtype).codRestrict
    (realOneOneChartClasses (d A) (holomorphicAtlasDerivative (d A))) fun a => by
      exact atlasDeRhamTwo_change_mem_realOneOne (s := id) (refined_analyticAt A) ordinary_analyticAt
        (refined_to_ordinary_analyticAt A) ordinary_cover a.property
  let G := (e.symm.toLinearMap.comp (realOneOneChartClasses (d A)
      (holomorphicAtlasDerivative (d A))).subtype).codRestrict
    (realOneOneChartClasses c (holomorphicAtlasDerivative c)) fun a => by
      exact atlasDeRhamTwo_change_mem_realOneOne ordinary_analyticAt (refined_analyticAt A)
        (ordinary_to_refined_analyticAt A) hk a.property
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact e.apply_symm_apply a.val
  · apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact e.symm_apply_apply a.val

end

end Uniruledness.AbelianCover
