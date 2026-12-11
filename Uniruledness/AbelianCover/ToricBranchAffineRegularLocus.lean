import Mathlib.Algebra.MvPolynomial.Rename
import Uniruledness.AbelianCover.ComplexPolynomialComplementFundamentalGroup
import Uniruledness.AbelianCover.ToricBranchAffineGraphProjection

/-!
# Moving loops into the regular-fiber part of the affine complement
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The complement of the four branch polynomials on vertex chart two. -/
def toricBranchAffineComplement : Set V :=
  {v | ∀ i : Fin 4, MvPolynomial.aeval v (hBranchPolynomialSection ℂ 2 i) ≠ 0}

private theorem toricBranchAffineComplement_isOpen : IsOpen toricBranchAffineComplement := by
  change IsOpen {v : V | ∀ i : Fin 4, MvPolynomial.aeval v (hBranchPolynomialSection ℂ 2 i) ≠ 0}
  have hEq : {v : V | ∀ i : Fin 4, MvPolynomial.aeval v (hBranchPolynomialSection ℂ 2 i) ≠ 0} =
      ⋂ i : Fin 4, {v : V | MvPolynomial.aeval v (hBranchPolynomialSection ℂ 2 i) ≠ 0} := by
    ext v
    simp only [mem_setOf_eq, mem_iInter]
  rw [hEq]
  exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (complexPolynomialEvaluation_continuous _) continuous_const

/-- The pairwise collision polynomial pulled back along the projection
to the first two affine coordinates. -/
def toricBranchAffineDiscriminant : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) toricBranchGraphDiscriminant

theorem toricBranchAffineDiscriminant_nonzero_iff (v : V) :
    MvPolynomial.aeval v toricBranchAffineDiscriminant ≠ 0 ↔
      Function.Injective (toricBranchGraphHeight (v ∘ (Fin.castSucc : Fin 2 → Fin 3))) := by
  rw [toricBranchAffineDiscriminant, MvPolynomial.aeval_rename, toricBranchGraphDiscriminant_nonzero_iff]

/-- The open locus of the affine complement where the four fiber
punctures are pairwise distinct. -/
def toricBranchAffineRegularLocus : Set toricBranchAffineComplement :=
  complexPolynomialNonvanishingWithin toricBranchAffineDiscriminant toricBranchAffineComplement

/-- Every affine-complement loop can be represented over distinct
fiber punctures. -/
theorem toricBranchAffineRegularLocus_fundamentalGroup_surjective (o : toricBranchAffineRegularLocus) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(toricBranchAffineRegularLocus, toricBranchAffineComplement)) o) := by
  apply complexPolynomialNonvanishingWithin_fundamentalGroup_surjective _ _ toricBranchAffineComplement_isOpen
  refine ⟨![0, 1, 0], (toricBranchAffineDiscriminant_nonzero_iff _).mpr ?_⟩
  have hEq : (![0, 1, 0] : V) ∘ (Fin.castSucc : Fin 2 → Fin 3) = ![0, 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hEq]
  intro b c h
  rw [toricBranchGraphHeight_transverse, toricBranchGraphHeight_transverse] at h
  exact toricBranchLineOffsets_injective (neg_injective h)

end

end Uniruledness.AbelianCover
