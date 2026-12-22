import Uniruledness.AbelianCover.HermitianCoordinateVolumeDeterminant
import Mathlib.RingTheory.AlgebraTower

/-!
# The ordered real coordinate basis used for Hermitian volume
-/

namespace Uniruledness.AbelianCover

noncomputable section

private def planeIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

private theorem planeOrderedFrame_planeIndex {X : Type*} {n : ℕ} (w : Fin n → Fin 2 → X)
    (i : Fin n) (a : Fin 2) : planeOrderedFrame w (planeIndex n (i, a)) = w i a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · fin_cases a <;> rfl
    · have h : planeIndex (n + 1) (j.succ, a) = (planeIndex n (j, a)).succ.succ := by
        apply Fin.ext
        change a.val + 2 * (j.val + 1) = a.val + 2 * j.val + 1 + 1
        omega
      rw [h]
      exact ih (fun j => w j.succ) j

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The standard real basis, with each real coordinate followed by its
imaginary coordinate, of a complex coordinate space. -/
def standardHermitianRealBasis {n : ℕ} (e : Fin n ≃ I) : Module.Basis (Fin (2 * n)) ℝ (I → ℂ) :=
  (Complex.basisOneI.smulTower' ((Pi.basisFun ℂ I).reindex e.symm)).reindex (planeIndex n)

/-- The ordered list of standard Hermitian coordinate vectors is the
real basis used when evaluating top forms. -/
theorem standardHermitianRealBasis_apply_eq_planeOrderedFrame {n : ℕ} (e : Fin n ≃ I) :
    ⇑(standardHermitianRealBasis e) = planeOrderedFrame (standardHermitianPlaneFrame e) := by
  funext i
  obtain ⟨⟨j, a⟩, rfl⟩ := (planeIndex n).surjective i
  rw [planeOrderedFrame_planeIndex]
  rw [standardHermitianRealBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.smulTower'_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp only [Complex.coe_basisOneI, Pi.basisFun_apply]
  fin_cases a <;> simp [standardHermitianPlaneFrame]

end

end Uniruledness.AbelianCover
