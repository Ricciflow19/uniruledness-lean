import Uniruledness.AbelianCover.LocalFractionNormFormula
import Uniruledness.AbelianCover.NormalizationFiberOrders

/-!
# The residue-weighted norm formula on the actual normalization fiber
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry IsLocalRing Module Order WithZero
open scoped BigOperators nonZeroDivisors

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (L : Type u) [Field L]
variable [CharZero X.functionField] [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable [IsLocallyNoetherian (fieldNormalization X L)]
variable {U : X.Opens} (hU : IsAffineOpen U) (q : Spec Γ(X, U))

set_option maxRecDepth 6144 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a base point of codimension one with a DVR stalk, the order
of the norm of an actual function on the normalization is the sum of
its orders at the fiber points weighted by their residue degrees. -/
theorem normalizationFiber_normOrder_eq_finsum
    (hT : IsDiscreteValuationRing (X.presheaf.stalk (hU.fromSpec q)))
    (z : (fieldNormalization X L).functionField) (hz : z ≠ 0) :
    let x := hU.fromSpec q
    let f := fieldNormalizationMap X L
    letI : Nonempty U := ⟨⟨x, affineOpen_fromSpec_mem hU q⟩⟩
    Scheme.ord (Algebra.norm X.functionField (fieldNormalizationFunctionFieldEquiv X L U hU z)) x =
      ∑ᶠ y : f.fiber x, Scheme.ord z (f.fiberι x y) * f.residueDegree (f.fiberι x y) := by
  let x := hU.fromSpec q
  let N := fieldNormalization X L
  let f := fieldNormalizationMap X L
  let F := X.functionField
  let T := X.presheaf.stalk x
  letI : Nonempty U := ⟨⟨x, affineOpen_fromSpec_mem hU q⟩⟩
  letI : IsDiscreteValuationRing T := hT
  letI : CharZero T := ⟨by
    intro a b h
    simpa only [map_natCast, Nat.cast_inj] using congrArg (algebraMap T F) h⟩
  letI : Algebra T L := ((algebraMap F L).comp (algebraMap T F)).toAlgebra
  letI : IsScalarTower T F L := IsScalarTower.of_algebraMap_eq' rfl
  let D := integralClosure T L
  letI : IsDedekindDomain D := integralClosure.isDedekindDomain T F L
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension F L
  letI : Module.Finite T D := IsIntegralClosure.finite T F L D
  letI : IsTorsionFree T L := Module.IsTorsionFree.trans_faithfulSMul T F L
  letI : IsTorsionFree T D := IsIntegralClosure.isTorsionFree T L
  let g := fieldNormalizationFunctionFieldEquiv X L U hU
  let E := normalizationAffineStalkPrimesOverEquiv X L hU q
  let e := normalizationStalkFiberEquiv X L hU q
  have hx : coheight x = 1 := by
    have h := (ringKrullDim_stalk_eq_coheight x).symm.trans (IsDiscreteValuationRing.ringKrullDim_eq_one T)
    exact_mod_cast h
  have h₀ : g z ≠ 0 := (map_ne_zero_iff g g.injective).mpr hz
  change Scheme.ord (Algebra.norm F (g z)) x = _
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
  change Multiplicative.toAdd ((Ring.ordFrac T (Algebra.norm F (g z))).unzeroD 1) = _
  rw [norm_order_eq_finsum_localOrders T D F L (g z) h₀, ← finsum_comp_equiv e]
  apply finsum_congr
  intro P
  let Q := E.symm P
  let B := Γ(N, f ⁻¹ᵁ U)
  let hV := hU.preimage f
  let y := hV.fromSpec (⟨Q.1, Q.2.1⟩ : Spec B)
  have hy : f.fiberι x (e P) = y := affineFiberPrimesOverEquiv_fiberι f hU hV q Q
  have hi := normalizationStalkFiberEquiv_inertiaDeg X L hU q P
  let ordP (J : (maximalIdeal T).primesOver D) : ℤ :=
    dedekindPrimeOrder D L J.1
      (Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.maximalIdeal T).ne_bot J.2) (g z)
  have ho : ordP (E Q) = Scheme.ord z y :=
    normalizationFiber_dedekindPrimeOrder_eq_schemeOrd X L hU q hT z Q
  have ho' : ordP P = Scheme.ord z y := (congrArg ordP (E.apply_symm_apply P)).symm.trans ho
  change ordP P * (P.1.inertiaDeg T : ℤ) =
    Scheme.ord z (f.fiberι x (e P)) * f.residueDegree (f.fiberι x (e P))
  rw [ho', hi, hy]

end

end Uniruledness.AbelianCover
