import Uniruledness.AbelianCover.ExceptionalSheetIdeals
import Uniruledness.AbelianCover.ExplicitToricKummerAction
import Uniruledness.AbelianCover.SplitCoverGenericLifts

/-!
# The deck group permutes the global exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalDeckBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev A := rayBoundary K 0
private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev a := rayBoundaryInclusion K 0
private abbrev p := toricKummerCoverMap K (hBranchRatio K)

/-- A global lift of the zero boundary to the normalization. -/
abbrev ExceptionalBoundaryLift :=
  {s : A K ⟶ Z K // s ≫ p K = a K}

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global exceptional sheets exhaust all lifts of the integral
boundary into the normalization. -/
def hBranchExceptionalSheetEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    ULift.{u} CoverCharacter ≃ ExceptionalBoundaryLift K := by
  letI : IsIntegral (A K) := rayZeroBoundary_isIntegral K
  let h := hBranchNormalization_boundaryGlobalSplit K hξ hω
  exact Equiv.ofBijective _ (splitCoverIntegralLifts_bijective h.choose h.choose_spec)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchExceptionalSheetEquiv_isClosedImmersion {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) (i : ULift.{u} CoverCharacter) :
    IsClosedImmersion ((hBranchExceptionalSheetEquiv K hξ hω i).val) := by
  let h := hBranchNormalization_boundaryGlobalSplit K hξ hω
  let q := h.choose.inv ≫ pullback.snd (a K) (p K)
  letI : IsClosedImmersion (a K) := rayBoundaryInclusion_isClosedImmersion K 0
  letI : IsClosedImmersion (pullback.snd (a K) (p K)) := inferInstance
  letI : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (h.choose.inv ≫ pullback.snd (a K) (p K)))
  exact (closedSplitUnion_sheetData (fun _ : ULift.{u} CoverCharacter => A K) q).1 i

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition by a deck automorphism acts on the geometric lifts. -/
def exceptionalBoundaryDeckAction {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    (g : CoverCharacter) : ExceptionalBoundaryLift K ≃ ExceptionalBoundaryLift K := by
  let D := hBranchCoverDeckIso K hω g
  have hD : D.hom ≫ p K = p K := hBranchCoverDeckIso_over_base K hω g
  have hInv : D.inv ≫ p K = p K := by
    calc
      _ = D.inv ≫ D.hom ≫ p K := congrArg (fun b => D.inv ≫ b) hD.symm
      _ = _ := Iso.inv_hom_id_assoc D (p K)
  refine
    { toFun := fun s => ⟨s.val ≫ D.hom, by rw [Category.assoc, hD, s.property]⟩
      invFun := fun s => ⟨s.val ≫ D.inv, by rw [Category.assoc, hInv, s.property]⟩
      left_inv := fun s => Subtype.ext (by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])
      right_inv := fun s => Subtype.ext (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) }

/-- The induced permutation of globally indexed exceptional sheets. -/
def hBranchExceptionalSheetDeckPerm {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) (g : CoverCharacter) :
    Equiv.Perm (ULift.{u} CoverCharacter) :=
  let E := hBranchExceptionalSheetEquiv K hξ hω
  (E.trans (exceptionalBoundaryDeckAction K hω g)).trans E.symm

set_option backward.isDefEq.respectTransparency false in
theorem hBranchExceptionalSheetDeckPerm_apply {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) (g : CoverCharacter)
    (i : ULift.{u} CoverCharacter) :
    (hBranchExceptionalSheetEquiv K hξ hω (hBranchExceptionalSheetDeckPerm K hξ hω g i)).val =
      (hBranchExceptionalSheetEquiv K hξ hω i).val ≫ (hBranchCoverDeckIso K hω g).hom := by
  let E := hBranchExceptionalSheetEquiv K hξ hω
  exact congrArg Subtype.val (E.apply_symm_apply (exceptionalBoundaryDeckAction K hω g (E i)))

set_option backward.isDefEq.respectTransparency false in
theorem hBranchExceptionalSheetDeckPerm_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    (g g' : CoverCharacter) (i : ULift.{u} CoverCharacter) :
    hBranchExceptionalSheetDeckPerm K hξ hω (g + g') i =
      hBranchExceptionalSheetDeckPerm K hξ hω g' (hBranchExceptionalSheetDeckPerm K hξ hω g i) := by
  apply (hBranchExceptionalSheetEquiv K hξ hω).injective
  apply Subtype.ext
  rw [hBranchExceptionalSheetDeckPerm_apply, hBranchExceptionalSheetDeckPerm_apply,
    hBranchExceptionalSheetDeckPerm_apply, hBranchCoverDeckIso_add, Category.assoc]

end

end Uniruledness.AbelianCover
