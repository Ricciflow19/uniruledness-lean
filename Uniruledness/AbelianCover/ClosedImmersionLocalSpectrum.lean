import Uniruledness.AbelianCover.SchemeLocalSpectrumStalks
import Uniruledness.AbelianCover.ClosedCurveAffineQuotient
import Uniruledness.AbelianCover.LocalOrderLengthComparison

/-!
# The local rings of integral closed subschemes and prime quotients
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable {X C : Scheme.{u}} [IsIntegral C] (c : C ⟶ X) [IsClosedImmersion c] (z : C)

/-- The generic point of an integral scheme is the image of the zero
prime in the local spectrum of any of its points. -/
theorem schemeLocalSpectrum_genericPoint :
    C.fromSpecStalk z (⊥ : PrimeSpectrum (C.presheaf.stalk z)) = genericPoint C := by
  letI := schemeLocalSpectrum_isPreimmersion z
  let j := C.fromSpecStalk z
  have h : genericPoint C ⤳ z := (genericPoint_spec C).specializes (Set.mem_univ z)
  have hRange : genericPoint C ∈ Set.range j := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  obtain ⟨p,hp⟩ := hRange
  let p₀ : PrimeSpectrum (C.presheaf.stalk z) := ⊥
  have hGen : j p ⤳ j p₀ := by
    rw [hp]
    exact (genericPoint_spec C).specializes (Set.mem_univ _)
  have hSpec := (IsPreimmersion.isEmbedding j).isInducing.specializes_iff.mp hGen
  have hpBot : p = p₀ := by
    apply PrimeSpectrum.ext
    have hLe := (PrimeSpectrum.le_iff_specializes p p₀).mpr hSpec
    have h₀ : p₀.asIdeal = (⊥ : Ideal (C.presheaf.stalk z)) := rfl
    change p.asIdeal ≤ p₀.asIdeal at hLe
    rw [h₀] at hLe ⊢
    exact le_antisymm hLe bot_le
  exact (congrArg j hpBot).symm.trans hp

/-- The kernel of a stalk map to a genuine integral closed subscheme
is the prime representing the generic image of that subscheme. -/
def closedImmersionStalkPrime : Spec (X.presheaf.stalk (c z)) where
  asIdeal := RingHom.ker (c.stalkMap z).hom
  isPrime := RingHom.ker_isPrime _

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
theorem closedImmersionStalkPrime_genericImage :
    X.fromSpecStalk (c z) (closedImmersionStalkPrime c z) = c (genericPoint C) := by
  have h := congrArg (fun f : Spec (C.presheaf.stalk z) ⟶ X =>
      f (⊥ : PrimeSpectrum (C.presheaf.stalk z))) (Scheme.SpecMap_stalkMap_fromSpecStalk c)
  change X.fromSpecStalk (c z) (Spec.map (c.stalkMap z) (⊥ : PrimeSpectrum (C.presheaf.stalk z))) =
      c (C.fromSpecStalk z (⊥ : PrimeSpectrum (C.presheaf.stalk z))) at h
  have hp : Spec.map (c.stalkMap z) (⊥ : PrimeSpectrum (C.presheaf.stalk z)) = closedImmersionStalkPrime c z := by
    apply PrimeSpectrum.ext
    exact (RingHom.ker_eq_comap_bot (c.stalkMap z).hom).symm
  rw [hp,schemeLocalSpectrum_genericPoint (C := C) z] at h
  exact h

/-- A prime of the ambient local ring representing the generic
image of the closed subscheme is its stalk-map kernel. -/
theorem closedImmersionStalkPrime_eq_of_genericImage
    (p : Spec (X.presheaf.stalk (c z)))
    (hp : X.fromSpecStalk (c z) p = c (genericPoint C)) :
    p = closedImmersionStalkPrime c z := by
  letI := schemeLocalSpectrum_isPreimmersion (c z)
  exact (IsPreimmersion.isEmbedding (X.fromSpecStalk (c z))).injective
    (hp.trans (closedImmersionStalkPrime_genericImage c z).symm)

/-- The local ring of the integral closed subscheme is precisely the
quotient of the original local ring by its corresponding prime. -/
def closedImmersionStalkQuotientEquiv :
    (X.presheaf.stalk (c z) ⧸ (closedImmersionStalkPrime c z).asIdeal) ≃+*
      C.presheaf.stalk z :=
  RingHom.quotientKerEquivOfSurjective (c.stalkMap_surjective z)

theorem closedImmersionStalkQuotientEquiv_apply (a : X.presheaf.stalk (c z)) :
    closedImmersionStalkQuotientEquiv c z (Ideal.Quotient.mk _ a) = c.stalkMap z a :=
  rfl

variable [IsLocallyNoetherian C]

/-- The length order of a regular germ in the prime quotient is
the actual scheme order on the closed integral subscheme. -/
theorem closedImmersionStalkQuotient_element_order (hz : coheight z = 1)
    (a : X.presheaf.stalk (c z)) (ha : a ∉ (closedImmersionStalkPrime c z).asIdeal) :
    Scheme.ord (algebraMap (C.presheaf.stalk z) C.functionField (c.stalkMap z a)) z =
      ((Ring.ord _ (Ideal.Quotient.mk (closedImmersionStalkPrime c z).asIdeal a)).toNat : ℤ) := by
  have hNonzero : c.stalkMap z a ≠ 0 := ha
  rw [schemeOrder_algebraMap_eq_localLength z hz _ hNonzero,
    ringOrder_ringEquiv (closedImmersionStalkQuotientEquiv c z),
    closedImmersionStalkQuotientEquiv_apply]

end

end Uniruledness.AbelianCover
