import Uniruledness.AbelianCover.ToricSurfaceOpenChartCompletion
import Uniruledness.AppendixA.AffineChartVanishingOrders
import Uniruledness.AbelianCover.LocalOrderLengthComparison

/-!
# Isolating height-one primes over a factorial localization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (M : Submonoid R) [Algebra R S] [IsLocalization M S] [UniqueFactorizationMonoid S]

/-- A height-one prime disjoint from the denominators has a nonzero
numerator that generates its extension in a factorial localization. -/
theorem exists_localized_prime_numerator (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (hd : Disjoint (M : Set R) (p : Set R)) :
    ∃ z : R, z ∈ p ∧ z ≠ 0 ∧ Prime (algebraMap R S z) ∧
      p.map (algebraMap R S) = Ideal.span {algebraMap R S z} := by
  let P := p.map (algebraMap R S)
  letI : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S p inferInstance hd
  have hP : P.height = 1 := (IsLocalization.height_map_of_disjoint (S := S) M p hd).trans hp
  obtain ⟨a,ha,hPrime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (I := P)
    inferInstance (Ideal.ne_bot_of_height_eq_one hP)
  have hGen := Ideal.eq_span_singleton_of_height_eq_one hP ha hPrime
  obtain ⟨⟨z,d⟩,hzd⟩ := IsLocalization.mk'_surjective (S := S) M a
  have he : a * algebraMap R S d = algebraMap R S z := by
    rw [← hzd]
    exact IsLocalization.mk'_spec S z d
  obtain ⟨unit,hu⟩ := IsLocalization.map_units S d
  have hAssoc : Associated a (algebraMap R S z) := ⟨unit,by rw [hu,he]⟩
  have hSpan := Ideal.span_singleton_eq_span_singleton.mpr hAssoc
  have hGen' := hGen.trans hSpan
  have hz : algebraMap R S z ∈ P := hGen'.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hz' : z ∈ p := by
    rw [← IsLocalization.under_map_of_isPrime_disjoint M S (I := p) inferInstance hd]
    exact hz
  have hPrime' := hAssoc.prime_iff.mp hPrime
  refine ⟨z,hz',?_,hPrime',hGen'⟩
  intro h
  exact hPrime'.ne_zero (h ▸ map_zero (algebraMap R S))

/-- The numerator generating the localized prime belongs to no other
height-one prime that also avoids the denominators. -/
theorem eq_of_localized_prime_numerator_mem
    (p q : Ideal R) [p.IsPrime] [q.IsPrime]
    (hq : q.height = 1) (hpM : Disjoint (M : Set R) (p : Set R))
    (hqM : Disjoint (M : Set R) (q : Set R))
    (z : R) (hz : Prime (algebraMap R S z))
    (hGen : p.map (algebraMap R S) = Ideal.span {algebraMap R S z})
    (hMem : z ∈ q) : q = p := by
  let Q := q.map (algebraMap R S)
  letI : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S q inferInstance hqM
  have hQ : Q.height = 1 := (IsLocalization.height_map_of_disjoint (S := S) M q hqM).trans hq
  have hGen' := Ideal.eq_span_singleton_of_height_eq_one hQ (Ideal.mem_map_of_mem _ hMem) hz
  have he : q.map (algebraMap R S) = p.map (algebraMap R S) := hGen'.trans hGen.symm
  rw [← IsLocalization.under_map_of_isPrime_disjoint M S (I := q) inferInstance hqM,
    he,IsLocalization.under_map_of_isPrime_disjoint M S (I := p) inferInstance hpM]

variable {A : CommRingCat.{u}} [IsDomain A]
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (f : Spec A ⟶ X) [IsOpenImmersion f] [Nonempty (Spec A)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Generation of a point prime after localizing at denominators
outside that prime also generates the maximal ideal of the actual stalk. -/
theorem affineChartFunctionFieldMap_order_eq_one_of_localized_generator
    (p : Spec A) (hp : coheight p = 1) (z : A) (hz : z ≠ 0)
    (N : Submonoid A) (T : Type u) [CommRing T] [Algebra A T] [IsLocalization N T]
    (hd : Disjoint (N : Set A) (p.asIdeal : Set A))
    (hGen : p.asIdeal.map (algebraMap A T) = Ideal.span {algebraMap A T z}) :
    Scheme.ord (affineChartFunctionFieldMap f z) (f p) = 1 := by
  let B := (Spec A).presheaf.stalk p
  letI : Algebra A B := StructureSheaf.stalkAlgebra A p
  letI : IsLocalization.AtPrime B p.asIdeal := StructureSheaf.IsLocalization.to_stalk A p
  letI : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B p.asIdeal
  have hUnit (b : N) : IsUnit (algebraMap A B b) :=
    IsLocalization.map_units B (⟨b,(Set.disjoint_left.mp hd) b.property⟩ : p.asIdeal.primeCompl)
  let j : T →+* B := IsLocalization.lift hUnit
  have hj : j.comp (algebraMap A T) = algebraMap A B := IsLocalization.lift_comp hUnit
  have hMax : IsLocalRing.maximalIdeal B = Ideal.span {StructureSheaf.toStalk A p z} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal B,← hj,← Ideal.map_map,hGen,
      Ideal.map_span,Set.image_singleton,IsLocalization.lift_eq hUnit]
    exact congrArg (fun b : B => Ideal.span {b}) (StructureSheaf.stalkAlgebra_map (R := A) p z)
  have hx : f p ∈ f ''ᵁ ⊤ := ⟨p,trivial,rfl⟩
  let g := affineChartStalkMap f hx
  let e := (asIso (f.stalkMap p)).commRingCatIsoToRingEquiv
  have he : e (g z) = StructureSheaf.toStalk A p z :=
    congrArg (fun k : A ⟶ B => k z) (affineChartStalkMap_comp_stalkMap f p hx)
  have hNonzero : g z ≠ 0 := by
    intro h
    apply hz
    apply affineChartFunctionFieldMap_injective f
    rw [← affineChartStalkMap_functionField f hx z,h,map_zero]
    exact (affineChartFunctionFieldMap f).hom.map_zero.symm
  have hOrd : Ring.ord B (StructureSheaf.toStalk A p z) = 1 := by
    change Module.length B (B ⧸ Ideal.span {StructureSheaf.toStalk A p z}) = 1
    rw [← hMax]
    letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal B)
    rw [Module.length_eq_of_surjective (R := B ⧸ IsLocalRing.maximalIdeal B)
      (S := B) Ideal.Quotient.mk_surjective]
    exact Module.length_eq_one _ _
  rw [← affineChartStalkMap_functionField f hx z,
    schemeOrder_algebraMap_eq_localLength (f p) ((coheight_eq_of_isOpenImmersion f).trans hp) (g z) hNonzero,
    ringOrder_ringEquiv e,he,hOrd]
  rfl

open Classical in
/-- One rational function on an integral scheme isolates any selected
height-one affine point among the primes surviving a factorial localization. -/
theorem exists_principalOrder_on_factorialLocalization
    (p : Spec A) (hp : coheight p = 1)
    (N : Submonoid A) (T : Type u) [CommRing T] [IsDomain T] [Algebra A T]
    [IsLocalization N T] [UniqueFactorizationMonoid T]
    (hd : Disjoint (N : Set A) (p.asIdeal : Set A)) :
    ∃ v : X.functionField, ∀ q : Spec A,
      Disjoint (N : Set A) (q.asIdeal : Set A) →
      Scheme.ord v (f q) = if q = p then 1 else 0 := by
  letI : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨z,hz,hz0,hPrime,hGen⟩ := exists_localized_prime_numerator (S := T) N p.asIdeal
    ((idealHeight_eq_coheight A p).trans hp) hd
  refine ⟨affineChartFunctionFieldMap f z,fun q hq => ?_⟩
  by_cases he : q = p
  · subst q
    rw [if_pos rfl]
    exact affineChartFunctionFieldMap_order_eq_one_of_localized_generator f p hp z hz0 N T hd hGen
  · rw [if_neg he]
    by_cases hHeight : coheight q = 1
    · apply affineChartFunctionFieldMap_order_eq_zero f q z
      intro hm
      letI : q.asIdeal.IsPrime := q.isPrime
      exact he (PrimeSpectrum.ext (eq_of_localized_prime_numerator_mem (S := T) N
        p.asIdeal q.asIdeal ((idealHeight_eq_coheight A q).trans hHeight) hd hq z hPrime hGen hm))
    · exact Scheme.ord_eq_zero_of_coheight_neq_one
        (fun h => hHeight ((coheight_eq_of_isOpenImmersion (x := q) f).symm.trans h)) _

end

end Uniruledness.AbelianCover
