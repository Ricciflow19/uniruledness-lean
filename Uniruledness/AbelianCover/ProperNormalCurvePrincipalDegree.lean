import Uniruledness.AbelianCover.ProperRationalWallMapFinite
import Uniruledness.AbelianCover.NormalLocalCurveValuationRing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Principal divisors have degree zero on proper normal integral curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA IntermediateField

noncomputable section

universe u

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  (g : X ⟶ Spec (CommRingCat.of K))

/-- The ground field map of a stalk, induced by the structure
morphism of the scheme. -/
def stalkGroundMap (x : X) : K →+* X.presheaf.stalk x :=
  (Spec.preimage (X.fromSpecStalk x ≫ g)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The ground field map of each stalk agrees with the ground field
map of the function field. -/
theorem stalkGroundMap_functionField (x : X) :
    (algebraMap (X.presheaf.stalk x) X.functionField).comp (stalkGroundMap K g x) =
      genericPointGroundMap K g := by
  have hgen := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hh : CommRingCat.ofHom (stalkGroundMap K g x) ≫
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      CommRingCat.ofHom (genericPointGroundMap K g) := by
    apply Spec.map_injective
    unfold stalkGroundMap genericPointGroundMap
    change Spec.map (Spec.preimage (X.fromSpecStalk x ≫ g) ≫
        X.presheaf.stalkSpecializes hgen) =
      Spec.map (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ g))
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc hgen]
  exact congrArg CommRingCat.Hom.hom hh

/-- A nonzero ground-field constant has order zero at every point of
an integral Noetherian scheme. -/
theorem constantRationalFunction_order_zero (a : K) (ha : a ≠ 0) (x : X) :
    Scheme.ord (genericPointGroundMap K g a) x = 0 := by
  have h := DFunLike.congr_fun (stalkGroundMap_functionField K g x) a
  change algebraMap (X.presheaf.stalk x) X.functionField (stalkGroundMap K g x a) =
    genericPointGroundMap K g a at h
  rw [← h]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map _)

/-- Over an algebraically closed field every principal Weil divisor on
a proper integral curve with valuation-ring stalks has degree zero. -/
theorem properValuationCurve_principal_degree_zero [IsAlgClosed K] [IsProper g]
    (hVal : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hDim : ∀ x : X, Order.coheight x ≤ 1) (v : X.functionField) :
    AlgebraicCycle.degree g (rationalFunctionCycle v) = 0 := by
  by_cases hv : v = 0
  · subst v
    have hz : rationalFunctionCycle (X := X) 0 = 0 := by ext x; simp
    rw [hz, map_zero]
  · by_cases ht : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)
    · exact properValuationCurve_principal_degree_zero_transcendental K 0 g v hv hVal hDim ht
    · letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
      have hAlg : IsAlgebraic K v := by
        by_contra h
        exact ht ((transcendental_iff_injective (x := v)).mp h)
      let L := K⟮v⟯
      letI : Algebra.IsAlgebraic K L := IntermediateField.isAlgebraic_adjoin_simple hAlg.isIntegral
      letI : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
      obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).surjective
        (⟨v, IntermediateField.mem_adjoin_simple_self K v⟩ : L)
      have hc' : genericPointGroundMap K g c = v := congrArg Subtype.val hc
      have hcn : c ≠ 0 := fun h => hv (hc'.symm.trans (h ▸ map_zero _))
      have hz : rationalFunctionCycle v = 0 := by
        ext x
        change Scheme.ord v x = 0
        rw [← hc']
        exact constantRationalFunction_order_zero K g c hcn x
      rw [hz, map_zero]

/-- On a proper normal integral curve over an algebraically closed
field the ordinary residue-degree-weighted degree vanishes on
every actual principal Weil divisor. -/
theorem properNormalCurve_principal_degree_zero [IsAlgClosed K] [IsProper g]
    (hDim : ∀ x : X, Order.coheight x ≤ 1)
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X.functionField) :
    AlgebraicCycle.degree g (rationalFunctionCycle v) = 0 :=
  properValuationCurve_principal_degree_zero K g
    (normalIntegralCurve_stalk_valuationRing X hDim hNormal) hDim v

end

end Uniruledness.AbelianCover
