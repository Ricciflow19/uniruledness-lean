import Uniruledness.AbelianCover.FiniteTypeCurveNormalization
import Uniruledness.AbelianCover.ClosedCurvePointResidueDegree
import Uniruledness.AbelianCover.BirationalOrdersOverClosedPoint
import Uniruledness.AbelianCover.NormalizationStalkFiberPrimes
import Uniruledness.AbelianCover.NormalizationSectionRestriction
import Uniruledness.AbelianCover.LocalOrderLengthComparison

/-!
# Local orders of sections on a curve and on its normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order IsLocalRing Algebra
open scoped TensorProduct BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
variable (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]
variable [IsLocallyNoetherian (fieldNormalization X X.functionField)]

include K g in
set_option maxRecDepth 5120 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local order of a regular section on an integral curve is
the sum of the orders of its pulled-back section on the branches of
the finite normalization. -/
theorem normalizationCurve_section_order_sum
    (hDim : ∀ x : X, coheight x ≤ 1)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (q : Spec Γ(X,U)) (hx : hU.fromSpec q ≠ genericPoint X)
    (a : Γ(X,U)) (ha : a ≠ 0) :
    let f := fieldNormalizationMap X X.functionField
    let E := fieldNormalizationFunctionFieldEquiv X X.functionField U hU
    Scheme.ord (X.germToFunctionField U a) (hU.fromSpec q) =
      ∑ᶠ y : f ⁻¹' {hU.fromSpec q},
        Scheme.ord (E.symm (X.germToFunctionField U a)) y.val := by
  classical
  let F := X.functionField
  let N := fieldNormalization X F
  let f := fieldNormalizationMap X F
  let V := f ⁻¹ᵁ U
  let hV := hU.preimage f
  let x := hU.fromSpec q
  let R := X.presheaf.stalk x
  let A := Γ(X,U)
  let B := Γ(N,V)
  let hxU := affineOpen_fromSpec_mem hU q
  letI : Nonempty V := fieldNormalization_preimage_nonempty X F U
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A R := (X.presheaf.germ U x hxU).hom.toAlgebra
  letI : Algebra R F := ((algebraMap F F).comp (algebraMap R F)).toAlgebra
  let D := integralClosure R F
  let C := B ⊗[A] R
  letI : Algebra R C := Algebra.TensorProduct.rightAlgebra
  letI : Module.Finite A B := RingHom.finite_algebraMap.mp
    (finiteTypeNormalization_affine_finite_normal K g U hU).1
  letI : Module.Finite R C := Module.Finite.of_surjective
    (Algebra.TensorProduct.commRight A R B).toLinearMap (Algebra.TensorProduct.commRight A R B).surjective
  let d := normalizationAffineBaseStalkModel X F U hU q
  letI : Module.Finite R D := Module.Finite.of_surjective d.toLinearMap d.surjective
  letI : IsFractionRing R F := inferInstance
  letI : IsFractionRing D F := integralClosure.isFractionRing_of_finite_extension F F
  letI : Algebra K R := (stalkGroundMap K g x).toAlgebra
  letI : Algebra K D := ((algebraMap R D).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R D := IsScalarTower.of_algebraMap_eq' rfl
  letI : FiniteDimensional K (ResidueField R) := closedPoint_residueField_finiteDimensional K g x
    (integralCurve_nonGeneric_isClosed X hDim x hx)
  have hx₁ := integralCurve_nonGeneric_coheight_one X hDim x hx
  letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx₁.le
  letI : Ring.DimensionLEOne R := domain_dimensionLEOne_of_krullDimLEOne R
  letI : Finite ((maximalIdeal R).primesOver D) :=
    (Algebra.QuasiFinite.finite_primesOver (S := D) (maximalIdeal R)).to_subtype
  letI : Fintype ((maximalIdeal R).primesOver D) := Fintype.ofFinite _
  let e := normalizationAffineStalkPrimesOverEquiv X F hU q
  let e' := (affineFiberPrimesOverEquiv f hU hV q).trans (f.fiberHomeo x).toEquiv
  letI : Fintype (q.asIdeal.primesOver B) := Fintype.ofEquiv _ e.symm
  letI : Fintype (f ⁻¹' {x}) := Fintype.ofEquiv _ e'
  let z := X.germToFunctionField U a
  let r := X.presheaf.germ U x hxU a
  have hz : z ≠ 0 := fun h => ha ((X.germToFunctionField_injective U) (h.trans (map_zero _).symm))
  have hrF : algebraMap R F r = z := X.algebraMap_germ_eq_germToFunctionField hxU a
  have hr : r ≠ 0 := fun h => hz (hrF.symm.trans (h ▸ map_zero _))
  let G := fieldNormalizationFunctionFieldEquiv X F U hU
  letI : IsFinite f := finiteTypeNormalizationMap_finite K g
  letI : Surjective f := ⟨fieldNormalizationMap_surjective X F⟩
  have hfη := dominant_genericPoint_eq f
  change Scheme.ord z x = ∑ᶠ y : f ⁻¹' {x}, Scheme.ord (G.symm z) y.val
  rw [← hrF, schemeOrder_algebraMap_eq_localLength x hx₁ r hr, hrF,
    finsum_eq_sum_of_fintype, ← e'.sum_comp]
  have H := finiteBirationalAlgebra_unweighted_orders_over_closedPoint_nat (S := D) K F r hr
  rw [H, Nat.cast_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro P _
  let Q := e P
  let p : Spec B := ⟨P.val,P.property.1⟩
  let y := hV.fromSpec p
  have hy : (e' P).val = y := by
    change ((f.fiberHomeo x) (affineFiberPrimesOverEquiv f hU hV q P)).val = _
    rw [Scheme.Hom.fiberHomeo_apply, affineFiberPrimesOverEquiv_fiberι]
  have hyx : f y = x := by
    rw [← hy]
    exact (e' P).property
  have hyη : y ≠ genericPoint N := fun h => hx (hyx.symm.trans (h ▸ hfη))
  have hy₁ := integralCurve_nonGeneric_coheight_one N
    (finiteTypeNormalization_coheight_le_one K g hDim) y hyη
  let hyV := affineOpen_fromSpec_mem hV p
  let b := f.app U a
  let s := N.presheaf.germ V y hyV b
  let W := Localization.AtPrime Q.val
  obtain ⟨j,hj⟩ := normalizationAffineStalk_exists_localEquiv X F hU q P
  have hG : G (algebraMap (N.presheaf.stalk y) N.functionField s) = z := by
    rw [N.algebraMap_germ_eq_germToFunctionField hyV,
      fieldNormalizationFunctionFieldEquiv_germ X F U hU b]
    exact ConcreteCategory.congr_hom (normalizationSectionsToField_comp_app X F U hU) a
  have hsz : algebraMap (N.presheaf.stalk y) N.functionField s = G.symm z := by
    rw [← hG,G.symm_apply_apply]
  have hs : s ≠ 0 := fun h => hz (hG.symm.trans (by rw [h,map_zero,map_zero]))
  have hd : d (algebraMap B C b) = algebraMap R D r := by
    apply IsFractionRing.injective D F
    rw [normalizationAffineBaseStalkModel_eval X F U hU q b,
      ← IsScalarTower.algebraMap_apply R D F, hrF]
    exact ConcreteCategory.congr_hom (normalizationSectionsToField_comp_app X F U hU) a
  have hj' : j s = algebraMap D W (algebraMap R D r) := (hj b).trans (congrArg (algebraMap D W) hd)
  change ((Ring.ord W (algebraMap D W (algebraMap R D r))).toNat : ℤ) =
    Scheme.ord (G.symm z) (e' P).val
  rw [hy, ← hsz, schemeOrder_algebraMap_eq_localLength y hy₁ s hs, ringOrder_ringEquiv j s, hj']

end

end Uniruledness.AbelianCover
