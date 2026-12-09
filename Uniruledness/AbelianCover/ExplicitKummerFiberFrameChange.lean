import Uniruledness.AbelianCover.BranchEvaluationFrameChange
import Uniruledness.AbelianCover.ExplicitToricKummerFiber

/-!
# Compatibility of the explicit character charts in the common function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

set_option maxHeartbeats 1500000 in
theorem branchAlgebraKummerFiberEquiv_frameChange {F : Type*} [Field F] [CharZero F]
    (s : Fin 4 → F) (v : Fˣ) (s' : Fin 4 → F) (hs' : scaleBranchSections s v = s')
    (h₀ : s 3 ≠ 0) (h₁ : s' 3 ≠ 0) (f : Fin 3 → F) (hf : ∀ i, f i ≠ 0)
    (hRatio : ∀ i, f i * s 3 = s i.castSucc)
    (hRatio' : ∀ i, f i * s' 3 = s' i.castSucc)
    {ζ : F} (hζ : IsPrimitiveRoot ζ 3) (hDim : Module.finrank F (KummerField f) = 27)
    (x : BranchAlgebra s) :
    branchAlgebraKummerFiberEquiv s' h₁ f hf hRatio' hζ hDim (branchFrameEquiv s v x) =
      branchAlgebraKummerFiberEquiv s h₀ f hf hRatio hζ hDim x := by
  subst s'
  let hRoot := exists_kummerField_radicals f hζ hf
  let t := Classical.choose hRoot
  have ht (i : Fin 3) : t i ^ 3 = algebraMap F (KummerField f) (f i) :=
    (Classical.choose_spec hRoot).1 i
  have hCube (i : Fin 3) : t i ^ 3 * algebraMap F (KummerField f) (s 3) =
      algebraMap F (KummerField f) (s i.castSucc) := by
    rw [ht, ← map_mul, hRatio]
  have hCube' (i : Fin 3) : t i ^ 3 * algebraMap F (KummerField f) (scaleBranchSections s v 3) =
      algebraMap F (KummerField f) (scaleBranchSections s v i.castSucc) := by
    rw [ht, ← map_mul, hRatio']
  exact evaluateBranchRadicals_frameChange s v t hCube hCube' x

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

noncomputable def hBranchGenericTransition (i j : MaximalChart) : (toricScheme K).functionFieldˣ :=
  toricFunctionFieldTransition K (divisorUnitCocycle K (boundaryDivisor 5)) i j

theorem hBranchFunctionFieldValue_transition (i j : MaximalChart) :
    scaleBranchSections (hBranchFunctionFieldValue K j) (hBranchGenericTransition K i j) =
      hBranchFunctionFieldValue K i := by
  funext b
  let c := divisorUnitCocycle K (boundaryDivisor 5)
  let t : c.Section := (ToricUnitCocycle.divisorSectionEquiv (R := K) (boundaryDivisor 5)).symm
    (hBranchSection K b)
  exact sectionCoordinates_compatible_in_functionField K t i j

set_option backward.isDefEq.respectTransparency false in
/-- Restricting through either branch frame gives the same element of the
specified Kummer field once the Cartier frame change has been applied. -/
theorem hBranchGenericFiberEquiv_frameChange [CharZero (toricScheme K).functionField]
    (i j : MaximalChart) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (x : BranchAlgebra (hBranchFunctionFieldValue K j)) :
    hBranchGenericFiberEquiv K i hζ
        (branchFrameEquiv (hBranchFunctionFieldValue K j) (hBranchGenericTransition K i j) x) =
      hBranchGenericFiberEquiv K j hζ x := by
  exact branchAlgebraKummerFiberEquiv_frameChange _ _ _ (hBranchFunctionFieldValue_transition K i j)
    (hBranchFunctionFieldValue_ne_zero K j 3) (hBranchFunctionFieldValue_ne_zero K i 3)
    (hBranchRatio K) (hBranchRatio_ne_zero K)
    (fun b => (eq_div_iff (hBranchFunctionFieldValue_ne_zero K j 3)).mp (hBranchRatio_eq_localQuotient K j b))
    (fun b => (eq_div_iff (hBranchFunctionFieldValue_ne_zero K i 3)).mp (hBranchRatio_eq_localQuotient K i b))
    hζ (hBranchRatio_degree27 K hζ) x

end Uniruledness.AbelianCover
