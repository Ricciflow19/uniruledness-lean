import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Uniruledness.AbelianCover.DiscreteValuationOrderComparison
import Uniruledness.AbelianCover.NormalizationStalkFiberPrimes
import Uniruledness.AbelianCover.PrimeFractionOrder

/-!
# Actual orders of vanishing in the fiber above a codimension-one point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory IsLocalRing IsLocalization Order WithZero
open scoped nonZeroDivisors TensorProduct

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
variable [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable [Algebra.IsSeparable X.functionField L]
variable [IsLocallyNoetherian (fieldNormalization X L)]
variable {U : X.Opens} (hU : IsAffineOpen U) (q : Spec Γ(X, U))

set_option maxRecDepth 5120 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order of an actual rational function at a point over a base
DVR is the order at the corresponding prime of the integral closure. -/
theorem normalizationFiber_dedekindPrimeOrder_eq_schemeOrd
    (hT : IsDiscreteValuationRing (X.presheaf.stalk (hU.fromSpec q)))
    (z : (fieldNormalization X L).functionField) :
    let N := fieldNormalization X L
    let f := fieldNormalizationMap X L
    let V := f ⁻¹ᵁ U
    let B := Γ(N, V)
    let T := X.presheaf.stalk (hU.fromSpec q)
    letI : Nonempty U := ⟨⟨hU.fromSpec q, affineOpen_fromSpec_mem hU q⟩⟩
    letI : Algebra Γ(X, U) B := (f.app U).hom.toAlgebra
    letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
    letI : IsScalarTower T X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsDiscreteValuationRing T := hT
    let D := integralClosure T L
    letI : IsDedekindDomain D := integralClosure.isDedekindDomain T X.functionField L
    letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension X.functionField L
    letI : Module.Finite T D := IsIntegralClosure.finite T X.functionField L D
    letI : Module.IsTorsionFree T L := Module.IsTorsionFree.trans_faithfulSMul T X.functionField L
    letI : Module.IsTorsionFree T D := IsIntegralClosure.isTorsionFree T L
    ∀ P : q.asIdeal.primesOver B,
      let Q := normalizationAffineStalkPrimesOverEquiv X L hU q P
      let hQ := Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.maximalIdeal T).ne_bot Q.2
      let y := (hU.preimage f).fromSpec (⟨P.1, P.2.1⟩ : Spec B)
      dedekindPrimeOrder D L Q.1 hQ (fieldNormalizationFunctionFieldEquiv X L U hU z) = Scheme.ord z y := by
  let N := fieldNormalization X L
  let f := fieldNormalizationMap X L
  let V := f ⁻¹ᵁ U
  let hV := hU.preimage f
  let A := Γ(X, U)
  let B := Γ(N, V)
  let x := hU.fromSpec q
  let T := X.presheaf.stalk x
  letI : Nonempty U := ⟨⟨x, affineOpen_fromSpec_mem hU q⟩⟩
  letI : Nonempty V := fieldNormalization_preimage_nonempty X L U
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A T := (X.presheaf.germ U x (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : IsScalarTower T X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsDiscreteValuationRing T := hT
  let D := integralClosure T L
  letI : IsDedekindDomain D := integralClosure.isDedekindDomain T X.functionField L
  letI : IsFractionRing D L := integralClosure.isFractionRing_of_finite_extension X.functionField L
  letI : Module.Finite T D := IsIntegralClosure.finite T X.functionField L D
  letI : Module.IsTorsionFree T L := Module.IsTorsionFree.trans_faithfulSMul T X.functionField L
  letI : Module.IsTorsionFree T D := IsIntegralClosure.isTorsionFree T L
  let g := fieldNormalizationFunctionFieldEquiv X L U hU
  change ∀ P : q.asIdeal.primesOver B, _
  intro P
  let Q := normalizationAffineStalkPrimesOverEquiv X L hU q P
  let hQ : Q.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.maximalIdeal T).ne_bot Q.2
  let p : Spec B := ⟨P.1, P.2.1⟩
  let y := hV.fromSpec p
  let hy := affineOpen_fromSpec_mem hV p
  let S := N.presheaf.stalk y
  let W := Localization.AtPrime Q.1
  letI := localizationAlgebraOfSubmonoidLe W L Q.1.primeCompl (nonZeroDivisors D)
    Q.1.primeCompl_le_nonZeroDivisors
  letI := localization_isScalarTower_of_submonoid_le W L Q.1.primeCompl (nonZeroDivisors D)
    Q.1.primeCompl_le_nonZeroDivisors
  letI := IsFractionRing.isFractionRing_of_isLocalization Q.1.primeCompl W L Q.1.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hQ W
  letI : Algebra B S := (N.presheaf.germ V y hy).hom.toAlgebra
  letI : IsLocalization.AtPrime S P.1 := affineOpenStalk_isLocalization hV p
  letI : Algebra S L := (g.toRingHom.comp (algebraMap S N.functionField)).toAlgebra
  let G : N.functionField ≃ₐ[S] L := { g with commutes' := fun _ => rfl }
  letI : IsFractionRing S L := IsFractionRing.of_algEquiv G
  obtain ⟨e, he⟩ := normalizationAffineStalk_exists_localEquiv X L hU q P
  letI : IsDiscreteValuationRing S := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  have hy₁ : coheight y = 1 := by
    have h := (ringKrullDim_stalk_eq_coheight y).symm.trans (IsDiscreteValuationRing.ringKrullDim_eq_one S)
    exact_mod_cast h
  have hEmbedding : (algebraMap W L).comp e.toRingHom = algebraMap S L := by
    apply IsLocalization.ringHom_ext P.1.primeCompl
    ext b
    change algebraMap W L (e (N.presheaf.germ V y hy b)) =
      g (algebraMap S N.functionField (N.presheaf.germ V y hy b))
    rw [he b, ← IsScalarTower.algebraMap_apply D W L,
      normalizationAffineBaseStalkModel_eval X L U hU q b,
      N.algebraMap_germ_eq_germToFunctionField hy,
      fieldNormalizationFunctionFieldEquiv_germ X L U hU b]
  change dedekindPrimeOrder D L Q.1 hQ (g z) = Scheme.ord z y
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy₁]
  change Multiplicative.toAdd ((Ring.ordFrac W (g z)).unzeroD 1) =
    Multiplicative.toAdd ((Ring.ordFrac S z).unzeroD 1)
  have h := dvrFractionOrder_eq_of_compatible_equiv e (fun a => RingHom.congr_fun hEmbedding a) (g z)
  exact congrArg (fun a : ℤᵐ⁰ => Multiplicative.toAdd (a.unzeroD 1))
    (h.symm.trans (dvrFractionOrder_eq_of_fractionFieldEquiv G z))

end

end Uniruledness.AbelianCover
