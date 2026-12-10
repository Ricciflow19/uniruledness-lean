import Uniruledness.AbelianCover.FractionalLogCotangentFrame

/-!
# Residues of actual fractional differentials in a branch frame
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι A Ω[A⁄K]) (q : ι → A) (hq : ∀ i, q i ≠ 0)

/-- The submodule of rational forms in the given logarithmic frame. -/
abbrev FractionalLogForms := (fractionalLogCotangentFrame K A L b q).range

def fractionalLogFormsFrameEquiv : (ι → A) ≃ₗ[A] FractionalLogForms K A L b q :=
  LinearEquiv.ofInjective _ (fractionalLogCotangentFrame_injective K A L b q hq)

/-- View a regular differential as a form in the fractional logarithmic module. -/
def regularToFractionalLogForms : Ω[A⁄K] →ₗ[A] FractionalLogForms K A L b q :=
  (fractionalLogFormsFrameEquiv K A L b q hq).toLinearMap.comp
    ((diagonalEquationMap q).comp b.equivFun.toLinearMap)

theorem regularToFractionalLogForms_coe (x : Ω[A⁄K]) :
    (regularToFractionalLogForms K A L b q hq x : Ω[L⁄K]) = KaehlerDifferential.map K K A L x :=
  DFunLike.congr_fun (fractionalLogCotangentFrame_regular K A L b q hq) x

/-- Reduce the logarithmic coefficient in each direction by its chosen
branch equation. A unit equation contributes the zero module. -/
def fractionalLogResidue : FractionalLogForms K A L b q →ₗ[A] (∀ i, A ⧸ Ideal.span {q i}) :=
  (diagonalResidueMap q).comp (fractionalLogFormsFrameEquiv K A L b q hq).symm.toLinearMap

theorem regularToFractionalLogForms_injective : Function.Injective (regularToFractionalLogForms K A L b q hq) :=
  (fractionalLogFormsFrameEquiv K A L b q hq).injective.comp
    ((diagonalEquationMap_injective q hq).comp b.equivFun.injective)

theorem fractionalLogResidue_surjective : Function.Surjective (fractionalLogResidue K A L b q hq) :=
  (diagonalResidueMap_surjective q).comp (fractionalLogFormsFrameEquiv K A L b q hq).symm.surjective

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of all branch residues is equivalent to regularity in the
original cotangent module. -/
theorem fractionalLogResidue_exact :
    Function.Exact (regularToFractionalLogForms K A L b q hq) (fractionalLogResidue K A L b q hq) := by
  intro x
  let E := fractionalLogFormsFrameEquiv K A L b q hq
  change diagonalResidueMap q (E.symm x) = 0 ↔ ∃ η : Ω[A⁄K], E (diagonalEquationMap q (b.equivFun η)) = x
  rw [diagonalResidue_exact q]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨b.equivFun.symm v, ?_⟩
    rw [b.equivFun.apply_symm_apply, hv, E.apply_symm_apply]
  · rintro ⟨η, hη⟩
    exact ⟨b.equivFun η, E.injective (by rw [hη, E.apply_symm_apply])⟩

end

end Uniruledness.AbelianCover
