import Mathlib.RingTheory.Etale.Field
import Uniruledness.AbelianCover.ExplicitNormalizationAffineFibers
import Uniruledness.AbelianCover.ExplicitToricNormalizationBoundary
import Uniruledness.AbelianCover.NormalizationOffBranches

/-!
# Étaleness off the branch divisors and reducedness of fibers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A field fiber of the character algebra is reduced precisely when
all four branch values are nonzero. -/
theorem branchAlgebra_isReduced_iff {F : Type u} [Field F] [CharZero F] (s : Fin 4 → F) :
    _root_.IsReduced (BranchAlgebra s) ↔ ∀ j, s j ≠ 0 := by
  constructor
  · intro h j
    letI := h
    have hc (i : Fin 3) : s i.castSucc * s 3 ^ 2 ≠ 0 := by
      intro hz
      let a := branchCoordinateCharacter i
      let r := branchBasis s a 1
      have hr : r ^ 3 = 0 := by rw [branchCoordinateBasis_cube, hz, map_zero]
      have hZero : r = 0 := _root_.IsReduced.eq_zero r ⟨3, hr⟩
      have hValue := congrArg (fun z => branchAlgebraCoordinates s z a) hZero
      change Finsupp.single a (1 : F) a = (0 : CoverCharacter →₀ F) a at hValue
      exact one_ne_zero (by simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using hValue)
    refine Fin.lastCases ?_ (fun i hi => hc i (by rw [hi, zero_mul])) j
    change s 3 ≠ 0
    intro h₃
    exact hc 0 (by simp [h₃])
  · intro h
    letI := branchAlgebra_etale_of_units s (fun i => isUnit_iff_ne_zero.mpr (h i))
      (isUnit_iff_ne_zero.mpr (by norm_num : (3 : F) ≠ 0))
    exact Algebra.FormallyUnramified.isReduced_of_field F (BranchAlgebra s)

variable (K : Type u) [Field K] [CharZero K]

local instance branchLocusBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
/-- Étaleness away from the four branches on each original toric chart. -/
theorem hBranchNormalization_etale_unramifiedChart [IsAlgClosed K] (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Etale (toricKummerCoverMap K (hBranchRatio K) ∣_ (hBranchUnramifiedChart K i ''ᵁ ⊤)) := by
  let R := ChartRing K (chartFacets i)
  let d := hBranchUnramifiedProduct K i
  let S := hBranchUnramifiedRing K i
  let f := hBranchUnramifiedChart K i
  let U := f ''ᵁ ⊤
  let r : Fin 4 → R := hBranchChartSections K i
  let s := algebraMap R S ∘ r
  let j := maximalChartInclusion K i
  letI : IsOpenImmersion j := maximalChartInclusion_isOpenImmersion K i
  letI : UniqueFactorizationMonoid R := maximalChartRing_uniqueFactorization K i
  have hd : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b _ hb
    exact hBranchFunctionFieldValue_ne_zero K i b (by simp [hBranchFunctionFieldValue, hb])
  letI : IsDomain S := Localization.Away.isDomain hd
  letI : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers d) S
  letI : IsIntegrallyClosed S := inferInstance
  letI : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of S)) := inferInstance
    exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let E := (affineChartCoordinates f).commRingCatIsoToRingEquiv
  letI : IsIntegrallyClosed Γ(toricScheme K, U) := IsIntegrallyClosed.of_equiv E
  have hUnit (b : Fin 4) : IsUnit (s b) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R S) (Finset.dvd_prod_of_mem r (Finset.mem_univ b)))
      (IsLocalization.Away.algebraMap_isUnit d)
  have hThree : IsUnit (3 : Γ(toricScheme K, U)) := by
    have h := (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map
      (E.toRingHom.comp (algebraMap K S))
    simpa only [map_ofNat] using h
  have hField : (affineChartFunctionFieldMap f).hom ∘ s = hBranchFunctionFieldValue K i := by
    funext b
    let h := affineChartFunctionFieldMap_restrict j (CommRingCat.ofHom (algebraMap R S)) f rfl
    exact congrArg (fun φ : CommRingCat.of R ⟶ (toricScheme K).functionField => φ (r b)) h
  have hχ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[(toricScheme K).functionField]
      KummerField (hBranchRatio K) := by
    rw [hField]
    exact hBranchGenericFiberEquiv K i hζ
  exact branchNormalization_etale_offBranches (toricScheme K) (KummerField (hBranchRatio K))
    U (hBranchUnramifiedChart_isAffine K i) (E ∘ s) (fun b => (hUnit b).map E.toRingHom) hThree hχ

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A field-valued fiber of the actual normalization is reduced
if and only if the base point lies off all four branch equations. -/
theorem hBranchNormalization_affineFiber_isReduced_iff (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    {F : Type u} [Field F] [CharZero F] (q : ChartRing K (chartFacets i) →+* F) :
    let v := Spec.map (CommRingCat.ofHom q) ≫ maximalChartInclusion K i
    let p := toricKummerCoverMap K (hBranchRatio K)
    AlgebraicGeometry.IsReduced (pullback v p) ↔ ∀ j, q (hBranchChartSections K i j) ≠ 0 := by
  obtain ⟨e, _, _⟩ := hBranchNormalization_affineFiber K i hζ q
  let R := BranchAlgebra (q ∘ hBranchChartSections K i)
  constructor
  · intro h
    letI := h
    have hR : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R)) :=
      isReduced_of_isOpenImmersion e.inv
    exact (branchAlgebra_isReduced_iff _).mp ((affine_isReduced_iff _).mp hR)
  · intro h
    letI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R)) :=
      (affine_isReduced_iff _).mpr ((branchAlgebra_isReduced_iff _).mpr h)
    exact isReduced_of_isOpenImmersion e.hom

end

end Uniruledness.AbelianCover
