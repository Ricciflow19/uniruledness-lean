import Uniruledness.AbelianCover.ReciprocalRationalWallMap
import Uniruledness.AbelianCover.FiniteWallCurvePrincipalDegree

/-!
# Dominance and the function-field parameter of the extended rational map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
  (g : X ⟶ Spec (CommRingCat.of K)) (w : WallIndex) (v : X.functionField)

local instance rationalWallParameterIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance rationalWallParameterChartImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

/-- If the rational parameter is transcendental over the ground
field, its generic-point map to the projective line is dominant. -/
theorem rationalWallGenericMap_dominant
    (h : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)) :
    IsDominant (rationalWallGenericMap K g w v) := by
  let r := CommRingCat.ofHom (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)
  let i := wallAffineChart K w 0
  letI : IsDominant (Spec.map r) := (isDominant_iff _).mpr (by
    change DenseRange (PrimeSpectrum.comap r.hom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot r.hom).mp h]
    exact bot_le)
  have hi : Spec.map (affineChartFunctionFieldMap i) ≫ i =
      (wallCurve K w).fromSpecStalk (genericPoint (wallCurve K w)) :=
    affineChartFunctionFieldMap_fromSpec i
  letI : IsDominant (Spec.map (affineChartFunctionFieldMap i) ≫ i) :=
    hi.symm ▸ genericPoint_map_dominant (wallCurve K w)
  letI : IsDominant i := IsDominant.of_comp (Spec.map (affineChartFunctionFieldMap i)) i
  change IsDominant (Spec.map r ≫ i)
  infer_instance

/-- Any scheme morphism extending the transcendental rational map is
dominant. -/
theorem rationalWallMap_dominant
    (f : X ⟶ wallCurve K w)
    (h : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K g) v))
    (hf : X.fromSpecStalk (genericPoint X) ≫ f = rationalWallGenericMap K g w v) :
    IsDominant f := by
  letI : IsDominant (X.fromSpecStalk (genericPoint X) ≫ f) :=
    hf.symm ▸ rationalWallGenericMap_dominant K g w v h
  exact IsDominant.of_comp (X.fromSpecStalk (genericPoint X)) f

set_option backward.isDefEq.respectTransparency false in
/-- The actual function-field map of an extension pulls back the
projective-line coordinate to the given rational function. -/
theorem rationalWallMap_functionFieldParameter
    (f : X ⟶ wallCurve K w) [IsDominant f]
    (hf : X.fromSpecStalk (genericPoint X) ≫ f = rationalWallGenericMap K g w v) :
    dominantFunctionFieldMap f (wallRationalParameter K w : (wallCurve K w).functionField) = v := by
  let i := wallAffineChart K w 0
  let c := affineChartFunctionFieldMap i
  have hi : Spec.map c ≫ i = (wallCurve K w).fromSpecStalk (genericPoint (wallCurve K w)) :=
    affineChartFunctionFieldMap_fromSpec i
  have hcomp := dominantFunctionFieldMap_fromSpec f
  rw [← hi, ← Category.assoc, ← Spec.map_comp, hf] at hcomp
  change Spec.map (c ≫ dominantFunctionFieldMap f) ≫ i =
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)) ≫ i at hcomp
  have hmap := Spec.map_injective ((cancel_mono i).mp hcomp)
  change (c ≫ dominantFunctionFieldMap f) Polynomial.X = v
  rw [hmap]
  exact Polynomial.eval₂_X _ _

/-- Every nonzero transcendental rational function on an integral
scheme whose stalks are valuation rings extends to a dominant
morphism to the geometric projective line with that parameter. -/
theorem rationalWallMap_exists_dominant_of_valuation_stalks (hv : v ≠ 0)
    (h : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hTrans : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)) :
    ∃ (f : X ⟶ wallCurve K w) (hf : IsDominant f),
      letI := hf
      f ≫ wallStructureMap K w = g ∧
        dominantFunctionFieldMap f (wallRationalParameter K w : (wallCurve K w).functionField) = v := by
  obtain ⟨f,hbase,hgen⟩ := rationalWallMap_exists_of_valuation_stalks K g w hv h
  letI : IsDominant f := rationalWallMap_dominant K g w v f hTrans hgen
  exact ⟨f,inferInstance,hbase,rationalWallMap_functionFieldParameter K g w v f hgen⟩

end

end Uniruledness.AbelianCover
