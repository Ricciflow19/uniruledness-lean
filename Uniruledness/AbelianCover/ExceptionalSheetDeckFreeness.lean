import Uniruledness.AbelianCover.BranchEvaluationDeckFreeness
import Uniruledness.AbelianCover.ExceptionalBoundaryAffineEvaluation
import Mathlib.Data.Fintype.EquivFin

/-!
# The global exceptional sheets form a regular deck orbit
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalFreenessBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The stabilizer of any global exceptional lift is trivial, as can
be checked on a single affine chart of the boundary. -/
theorem exceptionalBoundaryDeckAction_free {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter)
    (s : ExceptionalBoundaryLift K)
    (h : exceptionalBoundaryDeckAction K (hξ.map_of_injective (hBranchGroundFieldMap K).injective) g s = s) :
    g = 0 := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  have hChart : ∃ (i : MaximalChart) (j : Fin 3), chartFacet i j = 0 := by decide
  obtain ⟨i, j, hj⟩ := hChart
  let J := Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) K)}
  letI : J.IsPrime := by
    simpa only [J, Set.image_singleton] using
      (MvPolynomial.span_X_image_isPrime (R := K) ({j} : Set (Fin 3)))
  letI : IsDomain (hBranchBoundaryQuotient K j) :=
    inferInstanceAs (IsDomain (MvPolynomial (Fin 3) K ⧸ J))
  exact branchEvaluation_characterAction_fixed_eq_zero _
    hξ g (exceptionalBoundaryBranchEvaluation K i j hj s hζ)
    (exceptionalBoundaryBranchEvaluation_constants K i j hj s hζ)
    (exceptionalBoundaryBranchEvaluation_fixed K i j hj s hξ g h)

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The action on the labelled exceptional sheets has no stabilizers. -/
theorem hBranchExceptionalSheetDeckPerm_fixed_eq_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g : CoverCharacter) (i : ULift.{u} CoverCharacter)
    (h : hBranchExceptionalSheetDeckPerm K hξ (hξ.map_of_injective (hBranchGroundFieldMap K).injective) g i = i) :
    g = 0 := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let E := hBranchExceptionalSheetEquiv K hξ hζ
  apply exceptionalBoundaryDeckAction_free K hξ g (E i)
  apply Subtype.ext
  exact (hBranchExceptionalSheetDeckPerm_apply K hξ hζ g i).symm.trans
    (congrArg (fun b => (E b).val) h)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A choice of one exceptional sheet labels all of them by the deck
group via its free and transitive action. -/
def hBranchExceptionalSheetOrbitEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (i : ULift.{u} CoverCharacter) :
    ULift.{u} CoverCharacter ≃ ULift.{u} CoverCharacter := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let D := hBranchExceptionalSheetDeckPerm K hξ hζ
  let F (g : ULift.{u} CoverCharacter) := D g.down i
  have hF : Function.Injective F := by
    intro g g' e
    have ht : D g'.down (D (g.down - g'.down) i) = D g'.down i := by
      rw [← hBranchExceptionalSheetDeckPerm_add K hξ hζ, sub_add_cancel]
      exact e
    have h0 := hBranchExceptionalSheetDeckPerm_fixed_eq_zero K hξ (g.down - g'.down) i
      ((D g'.down).injective ht)
    exact (Equiv.ulift : ULift.{u} CoverCharacter ≃ CoverCharacter).injective (sub_eq_zero.mp h0)
  exact Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- With the orbit labels, any deck transformation acts by
translation by its character. -/
theorem hBranchExceptionalSheetOrbitEquiv_translate {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (i : ULift.{u} CoverCharacter) (g g' : CoverCharacter) :
    let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
    hBranchExceptionalSheetOrbitEquiv K hξ i (ULift.up (g + g')) =
      hBranchExceptionalSheetDeckPerm K hξ hζ g' (hBranchExceptionalSheetOrbitEquiv K hξ i (ULift.up g)) :=
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  hBranchExceptionalSheetDeckPerm_add K hξ hζ g g' i

end

end Uniruledness.AbelianCover
