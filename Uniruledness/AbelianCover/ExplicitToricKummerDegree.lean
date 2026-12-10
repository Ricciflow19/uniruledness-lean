import Uniruledness.AbelianCover.ExplicitBranchFirstChart
import Uniruledness.AbelianCover.ToricKummerCover
import Uniruledness.AppendixA.AffineChartVanishingOrders

/-!
# Degree of the Kummer extension for the four explicit toric sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance : IsLocallyNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  exact LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)

local instance branchMaximalChart_isOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

set_option backward.isDefEq.respectTransparency false in
noncomputable def hBranchFunctionFieldValue (i : MaximalChart) (b : Fin 4) :
    (toricScheme K).functionField := by
  let _ := maximalChartInclusion_isOpenImmersion K i
  exact affineChartFunctionFieldMap (A := CommRingCat.of (ChartRing K (chartFacets i)))
    (maximalChartInclusion K i) ((hBranchSection K b).onChart i)

set_option backward.isDefEq.respectTransparency false in
theorem hBranchFunctionFieldValue_first_ne_zero (b : Fin 4) :
    hBranchFunctionFieldValue K 0 b ≠ 0 := by
  let _ := maximalChartInclusion_isOpenImmersion K 0
  intro h
  apply (hBranchSection_firstChart_prime K b).ne_zero
  exact (affineChartFunctionFieldMap_injective (maximalChartInclusion K 0))
    (by simpa only [hBranchFunctionFieldValue, map_zero] using h)

noncomputable def hBranchRatio (i : Fin 3) : (toricScheme K).functionField :=
  hBranchFunctionFieldValue K 0 i.castSucc / hBranchFunctionFieldValue K 0 3

theorem hBranchRatio_ne_zero (i : Fin 3) : hBranchRatio K i ≠ 0 :=
  div_ne_zero (hBranchFunctionFieldValue_first_ne_zero K _) (hBranchFunctionFieldValue_first_ne_zero K _)

noncomputable def hBranchPrimePoint (j : Fin 3) : faceScheme K (chartFacets 0) :=
  ⟨Ideal.span {((hBranchSection K j.castSucc).onChart 0)},
    (Ideal.span_singleton_prime (hBranchSection_firstChart_prime K j.castSucc).ne_zero).mpr
      (hBranchSection_firstChart_prime K j.castSucc)⟩

noncomputable def hBranchGenericPoint (j : Fin 3) : toricScheme K :=
  maximalChartInclusion K 0 (hBranchPrimePoint K j)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchFunctionFieldValue_order (b : Fin 4) (j : Fin 3) :
    Scheme.ord (hBranchFunctionFieldValue K 0 b) (hBranchGenericPoint K j) =
      if b = j.castSucc then 1 else 0 := by
  let _ := maximalChartInclusion_isOpenImmersion K 0
  by_cases h : b = j.castSucc
  · subst b
    rw [if_pos rfl]
    exact affineChartFunctionFieldMap_order_eq_one (maximalChartInclusion K 0) (hBranchPrimePoint K j)
      _ (hBranchSection_firstChart_prime K j.castSucc).ne_zero rfl
  · rw [if_neg h]
    apply affineChartFunctionFieldMap_order_eq_zero (maximalChartInclusion K 0) (hBranchPrimePoint K j)
    intro hMem
    exact hBranchSection_firstChart_not_dvd K j.castSucc b (Ne.symm h) (Ideal.mem_span_singleton.mp hMem)

theorem hBranchRatio_order (i j : Fin 3) :
    Scheme.ord (hBranchRatio K i) (hBranchGenericPoint K j) = if i = j then 1 else 0 := by
  rw [hBranchRatio, Scheme.ord_div _ (hBranchFunctionFieldValue_first_ne_zero K _)
    (hBranchFunctionFieldValue_first_ne_zero K _), hBranchFunctionFieldValue_order,
    hBranchFunctionFieldValue_order]
  have hLast : (3 : Fin 4) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp [Fin.castSucc_inj, hLast]

/-- The explicit sections give the degree-27 extension in the construction. -/
theorem hBranchRatio_degree27 [CharZero (toricScheme K).functionField]
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Module.finrank (toricScheme K).functionField (KummerField (hBranchRatio K)) = 27 :=
  finrank_kummerField_of_branchOrders (hBranchRatio K) hζ (hBranchRatio_ne_zero K)
    (hBranchGenericPoint K) (hBranchRatio_order K)

end Uniruledness.AbelianCover
