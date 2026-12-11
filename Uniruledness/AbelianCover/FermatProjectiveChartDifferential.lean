import Uniruledness.AbelianCover.AffineFermatCotangent
import Uniruledness.AbelianCover.CotangentAlgebraEquivalences
import Uniruledness.AbelianCover.FermatCyclicFieldDifferential
import Uniruledness.AbelianCover.FermatProjectiveFieldCharts

/-!
# Actual differential generators on the projective Fermat charts
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable (K : Type) [Field K] [CharZero K]

private abbrev J (i : Fin 3) := {j : Fin 3 // j ≠ i}

private def cyclicVariables (i : Fin 3) : Fin 2 ≃ J i where
  toFun j := ⟨i + j.succ, by fin_cases i <;> fin_cases j <;> decide⟩
  invFun j := if j.val = i + 1 then 0 else 1
  left_inv j := by fin_cases i <;> fin_cases j <;> decide
  right_inv j := by
    apply Subtype.ext
    have hCases : ∀ a b : Fin 3, b ≠ a → b = a + 1 ∨ b = a + 2 := by decide
    have hNe : i + 2 ≠ i + 1 := by fin_cases i <;> decide
    rcases hCases i j.val j.property with h | h
    · change i + (if j.val = i + 1 then (0 : Fin 2) else 1).succ = j.val
      rw [if_pos h]
      exact h.symm
    · change i + (if j.val = i + 1 then (0 : Fin 2) else 1).succ = j.val
      rw [if_neg (fun he => hNe (h.symm.trans he))]
      exact h.symm

private abbrev A (i : Fin 3) := hypersurfaceAffineRing (F := fermatPlaneEquation K) i

private abbrev coordinate (i : Fin 3) (j : Fin 2) : A K i :=
  Ideal.Quotient.mk _ (MvPolynomial.X (cyclicVariables i j))

/-- The regular Fermat differential in the cyclic coordinates of an
actual affine chart of the projective curve. -/
def fermatProjectiveChartDifferential (i : Fin 3) : Ω[A K i⁄K] :=
  fermatDifferential (D K (A K i)) (coordinate K i 0) (coordinate K i 1)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same differential freely generates the cotangent module in
every actual projective affine chart. -/
theorem fermatProjectiveChartDifferential_generates (i : Fin 3) :
    Function.Bijective (fun a : A K i => a • fermatProjectiveChartDifferential K i) := by
  let e := (affineFermatRenameEquiv K (cyclicVariables i)).trans (fermatPlaneAffineRingEquiv K i).symm
  let E := cotangentOfAlgEquiv e
  let H := affineFermatCotangentEquiv K
  let x (j : Fin 2) : AffineFermatRing K (Fin 2) := Ideal.Quotient.mk _ (MvPolynomial.X j)
  have hx (j : Fin 2) : e (x j) = coordinate K i j := by
    change (fermatPlaneAffineRingEquiv K i).symm
      (affineFermatRenameEquiv K (cyclicVariables i) (x j)) = _
    apply (fermatPlaneAffineRingEquiv K i).injective
    rw [AlgEquiv.apply_symm_apply, affineFermatRenameEquiv_coordinate, fermatPlaneAffineRingEquiv_mk]
  have hE : E (affineFermatDifferential K) = fermatProjectiveChartDifferential K i := by
    change cotangentOfAlgEquiv e (fermatDifferential (D K _) (x 0) (x 1)) = _
    simp only [fermatProjectiveChartDifferential, fermatDifferential, map_sub,
      cotangentOfAlgEquiv_smul, cotangentOfAlgEquiv_D, hx]
  have h (a : A K i) : E (H (e.symm a)) = a • fermatProjectiveChartDifferential K i := by
    change cotangentOfAlgEquiv e (affineFermatCotangentEquiv K (e.symm a)) = _
    rw [affineFermatCotangentEquiv_apply, cotangentOfAlgEquiv_smul, AlgEquiv.apply_symm_apply]
    exact congrArg (a • ·) hE
  rw [← funext h]
  exact E.bijective.comp (H.bijective.comp e.symm.bijective)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a field-valued point, the genuine generator evaluates to the
cyclic differential in the common coordinate field. -/
theorem fermatProjectiveChartDifferential_toField {L : Type} [Field L] [Algebra K L]
    (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0) (i : Fin 3) (hi : w i ≠ 0) :
    cotangentOfAlgHom (fermatFieldChartEvaluation K w h i hi) (fermatProjectiveChartDifferential K i) =
      fermatCyclicFieldDifferential (K := K) w i := by
  simp only [fermatProjectiveChartDifferential, fermatCyclicFieldDifferential, fermatDifferential, map_sub,
    cotangentOfAlgHom_smul, cotangentOfAlgHom_D, coordinate, fermatFieldChartEvaluation_coordinate] <;> rfl

end

end Uniruledness.AbelianCover
