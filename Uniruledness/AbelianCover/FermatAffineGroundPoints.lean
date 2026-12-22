import Uniruledness.AbelianCover.AffineFermatCurve
import Uniruledness.AppendixA.AffineExtensionFieldPoints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Ground points of the affine Fermat scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]

private abbrev A := AffineFermatRing K (Fin 2)
private abbrev P := MvPolynomial (Fin 2) K
private abbrev Q : P K →ₐ[K] A K := Ideal.Quotient.mkₐ K _

/-- The complex equation, or its counterpart over any extension field,
used for the two coordinates of an affine Fermat point. -/
def affineFermatSolutions := {z : L × L // z.1 ^ 3 + z.2 ^ 3 = -1}

private def solutionCoordinates (z : affineFermatSolutions L) (i : Fin 2) : L :=
  if i = 0 then z.val.1 else z.val.2

private theorem eval_solution_equation (z : affineFermatSolutions L) :
    MvPolynomial.aeval (solutionCoordinates L z) (affineFermatEquation K (Fin 2)) = 0 := by
  simp [affineFermatEquation, Fin.sum_univ_two, solutionCoordinates, z.property]

private def solutionEvaluation (z : affineFermatSolutions L) : A K →ₐ[K] L := by
  let e : P K →ₐ[K] L := MvPolynomial.aeval (solutionCoordinates L z)
  have h : Ideal.span {affineFermatEquation K (Fin 2)} ≤ RingHom.ker e.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (eval_solution_equation K L z)))
  exact Ideal.Quotient.liftₐ _ e (fun _ hk => RingHom.mem_ker.mp (h hk))

private theorem solutionEvaluation_coordinate (z : affineFermatSolutions L) (i : Fin 2) :
    solutionEvaluation K L z (Q K (MvPolynomial.X i)) = solutionCoordinates L z i := by
  change (MvPolynomial.aeval (R := K) (solutionCoordinates L z)) (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private def evaluationSolution (e : A K →ₐ[K] L) : affineFermatSolutions L := by
  let q := e.comp (Q K)
  refine ⟨(q (MvPolynomial.X 0), q (MvPolynomial.X 1)), ?_⟩
  have hQ : Q K (affineFermatEquation K (Fin 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h : q (affineFermatEquation K (Fin 2)) = 0 := by
    change e (Q K _) = _
    rw [hQ, map_zero]
  simp only [affineFermatEquation, map_add, map_one, map_sum, map_pow, Fin.sum_univ_two] at h
  change q (MvPolynomial.X 0) ^ 3 + q (MvPolynomial.X 1) ^ 3 = -1
  linear_combination h

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric ground points of the coordinate algebra correspond
exactly to the ordinary pairs satisfying the affine Fermat equation. -/
def affineFermatEvaluationEquiv : (A K →ₐ[K] L) ≃ affineFermatSolutions L where
  toFun := evaluationSolution K L
  invFun := solutionEvaluation K L
  left_inv e := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change solutionEvaluation K L (evaluationSolution K L e) (Q K (MvPolynomial.X i)) =
      e (Q K (MvPolynomial.X i))
    rw [solutionEvaluation_coordinate]
    fin_cases i <;> rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change solutionEvaluation K L z (Q K (MvPolynomial.X 0)) = z.val.1
      rw [solutionEvaluation_coordinate]
      rfl
    · change solutionEvaluation K L z (Q K (MvPolynomial.X 1)) = z.val.2
      rw [solutionEvaluation_coordinate]
      rfl

private abbrev S := Spec (CommRingCat.of (A K))
private abbrev specL := Spec (CommRingCat.of L)
private abbrev specK := Spec (CommRingCat.of K)
private abbrev structureK : S K ⟶ specK K := Spec.map (CommRingCat.ofHom (algebraMap K (A K)))
private abbrev pointK : specL L ⟶ specK K := Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The actual scheme morphisms from the extension field over the
ground field are exactly the ordinary solutions of the affine equation. -/
def affineFermatSchemePointsEquiv :
    {x : specL L ⟶ S K // x ≫ structureK K = pointK K L} ≃ affineFermatSolutions L :=
  (Uniruledness.AppendixA.affineExtensionFieldPointEquiv K L (A K)).trans
    (affineFermatEvaluationEquiv K L)

end

end Uniruledness.AbelianCover
