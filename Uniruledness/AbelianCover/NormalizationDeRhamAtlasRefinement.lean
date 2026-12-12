import Uniruledness.AbelianCover.HolomorphicAtlasChange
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

end

end Uniruledness.AbelianCover
