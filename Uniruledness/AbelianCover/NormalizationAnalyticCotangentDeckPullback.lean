import Uniruledness.AbelianCover.HolomorphicCotangentPullback
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDirectImage
import Uniruledness.AbelianCover.NormalizationDeckDeRham

/-!
# Deck pullback on the actual analytic cotangent direct image
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev D (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (D p).chart

private theorem chartTransition (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (c j)) x :=
  (D i).transition_analyticAt (D j) x hx.1 hx.2

/-- Deck pullback gives a complex-linear operator on analytic cotangent
sections over every deck-invariant open of the normalization. -/
def normalizationAnalyticCotangentDeckPullback (g : NormalizationComplexDeckGroup)
    (U : Opens Z) (hU : MapsTo (fun p : Z => g • p) (U : Set Z) U) :
    holomorphicCotangentSections c U →ₗ[ℂ] holomorphicCotangentSections c U :=
  holomorphicCotangentPullback (normalizationDeck_holomorphicAtlasChartMap g)
    chartTransition chartTransition id
    (fun p => (normalizationComplexPoint_has_analyticChart p).choose_spec) hU

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback in a fixed pair of ordinary charts uses the derivative
of the deck action in those charts. -/
theorem normalizationAnalyticCotangentDeckPullback_apply_chart (g : NormalizationComplexDeckGroup)
    (U : Opens Z) (hU : MapsTo (fun p : Z => g • p) (U : Set Z) U)
    (b : holomorphicCotangentSections c U) (i j : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c U i) (hj : g • (c i).symm x ∈ (c j).source) :
    let P := c j ∘ (fun p : Z => g • p) ∘ (c i).symm
    holomorphicCotangentCoordinates c U (normalizationAnalyticCotangentDeckPullback g U hU b) i x =
      (holomorphicCotangentCoordinates c U b j (P x)).comp (fderiv ℂ P x) :=
  holomorphicCotangentPullback_apply_chart (normalizationDeck_holomorphicAtlasChartMap g)
    chartTransition chartTransition id
    (fun p => (normalizationComplexPoint_has_analyticChart p).choose_spec) hU b i j x hx hj

/-- Every preimage of an open set of the toric base is deck-invariant. -/
theorem normalizationDeck_mapsTo_toricPreimage (g : NormalizationComplexDeckGroup)
    (U : Opens Y) :
    MapsTo (fun p : Z => g • p)
      (normalizationComplexProjection ⁻¹' (U : Set Y))
      (normalizationComplexProjection ⁻¹' (U : Set Y)) := by
  intro p hp
  change normalizationComplexProjection (g • p) ∈ U
  rw [normalizationComplexDeck_proj]
  exact hp

set_option maxHeartbeats 8300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The deck transformations act by pullback on each section space
of the analytic cotangent direct image on the toric base. -/
def normalizationAnalyticCotangentDirectImageDeckPullback (g : NormalizationComplexDeckGroup)
    (U : Opens Y) :
    normalizationAnalyticCotangentDirectImage.obj.obj (op U) →ₗ[ℂ]
      normalizationAnalyticCotangentDirectImage.obj.obj (op U) :=
  normalizationAnalyticCotangentDeckPullback g (normalizationComplexProjectionTopCat.frameHom U)
    (normalizationDeck_mapsTo_toricPreimage g U)

end

end Uniruledness.AbelianCover
