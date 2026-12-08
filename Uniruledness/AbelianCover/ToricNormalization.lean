import Uniruledness.AbelianCover.FieldNormalizationFinite
import Uniruledness.AppendixA.AffineChartFunctionField
import Uniruledness.AppendixA.AffinePicard
import Uniruledness.AppendixA.ToricSmooth

/-!
# Finiteness of normalization over the toric threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory
open Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

local instance toricNormalization_integral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance toricNormalization_noetherian : IsLocallyNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  exact LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)

variable (L : Type u) [Field L] [Algebra (toricScheme K).functionField L]
variable [FiniteDimensional (toricScheme K).functionField L]
variable [Algebra.IsSeparable (toricScheme K).functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- The toric normalization in a finite separable extension is finite over the threefold. -/
theorem toricNormalizationMap_finite : IsFinite (fieldNormalizationMap (toricScheme K) L) := by
  let X := toricScheme K
  let f := fieldNormalizationMap X L
  let g (i : MaximalChart) : Spec (CommRingCat.of (ChartRing K (chartFacets i))) ⟶ X :=
    maximalChartInclusion K i
  let _ (i : MaximalChart) : IsOpenImmersion (g i) := maximalChartInclusion_isOpenImmersion K i
  let U (i : MaximalChart) : X.affineOpens := ⟨(g i).opensRange, isAffineOpen_opensRange (g i)⟩
  have hCover : ⨆ i, (U i : X.Opens) = ⊤ := (maximalChartCover K).iSup_opensRange
  apply (HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite) (f := f) U hCover).mpr
  intro i
  let V : X.Opens := U i
  have hV : IsAffineOpen V := (U i).property
  refine ⟨hV.preimage f, ?_⟩
  let _ : IsIntegral (faceScheme K (chartFacets i)) := faceScheme_isIntegral K _
  let _ : Nonempty V := by
    obtain ⟨p⟩ : Nonempty (faceScheme K (chartFacets i)) := inferInstance
    exact ⟨⟨g i p, ⟨p, rfl⟩⟩⟩
  let _ : UniqueFactorizationMonoid (ChartRing K (chartFacets i)) :=
    maximalChartRing_uniqueFactorization K i
  let _ : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : IsIntegrallyClosed Γ(X, V) := by
    rw [show V = g i ''ᵁ (⊤ : (faceScheme K (chartFacets i)).Opens) from
      (g i).image_top_eq_opensRange.symm]
    exact IsIntegrallyClosed.of_equiv (affineChartCoordinates (g i)).commRingCatIsoToRingEquiv
  have hApp : (f.app V).hom.Finite := fieldNormalizationMap_finite_app X L V hV
  have e := arrowResLEAppIso f V (f ⁻¹ᵁ V) le_rfl
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at e
  exact (RingHom.finite_respectsIso.arrow_mk_iso_iff e).mpr hApp

end Uniruledness.AbelianCover
