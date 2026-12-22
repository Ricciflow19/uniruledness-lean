import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Uniruledness.AppendixA.AffinePicard
import Uniruledness.AppendixA.ToricTorusPrincipalDivisors

/-!
# Discrete valuation rings at the toric codimension-one points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

universe u

noncomputable section

local instance toricCodimensionOneIntegral (K : Type u) [Field K] : IsIntegral (toricScheme K) :=
  toricScheme_isIntegral K

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every codimension-one stalk of the actual toric threefold is a DVR. -/
theorem toricStalk_isDiscreteValuationRing (K : Type u) [Field K]
    (x : toricScheme K) (hx : coheight x = 1) :
    IsDiscreteValuationRing ((toricScheme K).presheaf.stalk x) := by
  obtain ⟨i, p, rfl⟩ := maximalCharts_jointlySurjective K x
  let A := CommRingCat.of (ChartRing K (chartFacets i))
  let j : Spec A ⟶ toricScheme K := maximalChartInclusion K i
  let V := (Spec A).presheaf.stalk p
  letI : IsOpenImmersion j := maximalChartInclusion_isOpenImmersion K i
  letI : IsIntegral (Spec A) := faceScheme_isIntegral K (chartFacets i)
  letI : IsLocallyNoetherian (toricScheme K) := by
    letI := toricStructureMap_smooth K
    exact LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion j
  letI : UniqueFactorizationMonoid A := maximalChartRing_uniqueFactorization K i
  letI : Algebra A V := StructureSheaf.stalkAlgebra A p
  letI : IsLocalization.AtPrime V p.asIdeal := StructureSheaf.IsLocalization.to_stalk A p
  letI : IsLocalRing V := IsLocalization.AtPrime.isLocalRing V p.asIdeal
  have hp : p.asIdeal.height = 1 :=
    (idealHeight_eq_coheight A p).trans ((coheight_eq_of_isOpenImmersion (x := p) j).symm.trans hx)
  obtain ⟨t, ht, hPrime⟩ := p.isPrime.exists_mem_prime_of_ne_bot (Ideal.ne_bot_of_height_eq_one hp)
  have hP : p.asIdeal = Ideal.span {t} := Ideal.eq_span_singleton_of_height_eq_one hp ht hPrime
  let u := algebraMap A V t
  have hu : u ≠ 0 := (map_ne_zero_iff (algebraMap A V)
    (IsLocalization.injective V p.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hPrime.ne_zero
  have hMax : IsLocalRing.maximalIdeal V = Ideal.span {u} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal V, hP, Ideal.map_span, Set.image_singleton]
  have hNotField : ¬ IsField V := by
    intro h
    have hZero := (IsLocalRing.isField_iff_maximalIdeal_eq (R := V)).mp h
    have hMem : u ∈ IsLocalRing.maximalIdeal V := hMax.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    exact hu (Ideal.mem_bot.mp (hZero ▸ hMem))
  have hPrincipal : (IsLocalRing.maximalIdeal V).IsPrincipal := ⟨⟨u, hMax⟩⟩
  letI : IsDiscreteValuationRing V :=
    ((IsDiscreteValuationRing.TFAE (R := V) hNotField).out 5 1).mp hPrincipal
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (asIso (j.stalkMap p)).commRingCatIsoToRingEquiv.symm

variable (K : Type u) [Field K]

private abbrev F := (toricScheme K).functionField
private abbrev A (x : toricScheme K) := (toricScheme K).presheaf.stalk x

/-- The ground map from the toric stalk into the chosen extension of
the function field. -/
noncomputable def toricStalkExtensionAlgebra (L : Type u) [Field L] [Algebra (F K) L]
    (x : toricScheme K) : Algebra (A K x) L :=
  ((algebraMap (F K) L).comp (algebraMap (A K x) (F K))).toAlgebra

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The integral closure of a codimension-one toric stalk in a finite
separable extension is finite and Dedekind, with that fraction field. -/
theorem toricCodimensionOneIntegralClosure (L : Type u) [Field L] [Algebra (F K) L]
    [FiniteDimensional (F K) L] [Algebra.IsSeparable (F K) L] (x : toricScheme K) (hx : coheight x = 1) :
    letI := toricStalkExtensionAlgebra K L x
    let C := integralClosure (A K x) L
    IsDedekindDomain C ∧ Module.Finite (A K x) C ∧ IsFractionRing C L := by
  letI := toricStalkExtensionAlgebra K L x
  letI : IsScalarTower (A K x) (F K) L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsDiscreteValuationRing (A K x) := toricStalk_isDiscreteValuationRing K x hx
  let C := integralClosure (A K x) L
  exact ⟨integralClosure.isDedekindDomain (A K x) (F K) L,
    IsIntegralClosure.finite (A K x) (F K) L C, integralClosure.isFractionRing_of_finite_extension (F K) L⟩

end

end Uniruledness.AbelianCover
