import Uniruledness.AbelianCover.BranchAlgebraFiber
import Uniruledness.AbelianCover.BranchFrameChange

/-!
# Invariance of the evaluation in a fixed cubic extension under frame changes
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The same cube roots evaluate the character algebra after changing the
common branch frame. The inverse transition cancels the change of denominator. -/
theorem evaluateBranchRadicals_frameChange
    (s : Fin 4 → R) (v : Rˣ) (t : Fin 3 → S)
    (h : ∀ i, t i ^ 3 * algebraMap R S (s 3) = algebraMap R S (s i.castSucc))
    (h' : ∀ i, t i ^ 3 * algebraMap R S (scaleBranchSections s v 3) =
      algebraMap R S (scaleBranchSections s v i.castSucc)) (x : BranchAlgebra s) :
    evaluateBranchRadicals (scaleBranchSections s v) t h' (branchFrameEquiv s v x) =
      evaluateBranchRadicals s t h x := by
  let e := evaluateBranchRadicals s t h
  let e' := (evaluateBranchRadicals (scaleBranchSections s v) t h').comp (branchFrameEquiv s v).toAlgHom
  let c := (branchAlgebraCoordinates s).symm.toAddMonoidHom
  let l := e'.toAddMonoidHom.comp c
  let r := e.toAddMonoidHom.comp c
  change l (branchAlgebraCoordinates s x) = r (branchAlgebraCoordinates s x)
  generalize branchAlgebraCoordinates s x = y
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single a r =>
    change evaluateBranchRadicals (scaleBranchSections s v) t h'
      (branchFrameEquiv s v (branchBasis s a r)) = evaluateBranchRadicals s t h (branchBasis s a r)
    rw [branchFrameEquiv_basis]
    unfold branchBasis
    rw [evaluateBranchRadicals_single, evaluateBranchRadicals_single]
    simp only [branchEvaluationMonomial, scaleBranchSections, map_mul, map_pow, mul_pow]
    have hv : algebraMap R S (↑(v⁻¹) : R) * algebraMap R S (v : R) = 1 := by
      rw [← map_mul]
      simp
    let n := characterDegree a
    let U : S := algebraMap R S (↑(v⁻¹) : R)
    let V : S := algebraMap R S (v : R)
    let c : S := algebraMap R S r
    let w : S := algebraMap R S (s 3) ^ n * ∏ i : Fin 3, t i ^ (a i).val
    calc
      _ = (U ^ n * V ^ n) * (c * w) := by dsimp only [n, U, V, c, w]; ring
      _ = c * w := by rw [← mul_pow, show U * V = 1 from hv, one_pow, one_mul]
      _ = _ := rfl

end Uniruledness.AbelianCover
