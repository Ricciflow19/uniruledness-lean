import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.CubicRootEtale

/-!
# The 27 root monomials form a basis of the cubic chart ring
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {A : Type*} [CommRing A]

private def cubicUnitDenominator (a : Fin 3 → A) : Fin 4 → A := Fin.lastCases 1 a

private theorem cubicUnitDenominator_last (a : Fin 3 → A) : cubicUnitDenominator a 3 = 1 := by
  first | rfl | rw [← show Fin.last 3 = (3 : Fin 4) by decide, cubicUnitDenominator, Fin.lastCases_last]

private theorem cubicUnitDenominator_castSucc (a : Fin 3 → A) (i : Fin 3) :
    cubicUnitDenominator a i.castSucc = a i := by
  simp [cubicUnitDenominator]

private theorem cubicRoot_unitDenominator_cube (a : Fin 3 → A) (i : Fin 3) :
    cubicRoot a i ^ 3 * algebraMap A (CubicRootAlgebra a) (cubicUnitDenominator a 3) =
      algebraMap A (CubicRootAlgebra a) (cubicUnitDenominator a i.castSucc) := by
  rw [cubicUnitDenominator_last, cubicUnitDenominator_castSucc, map_one, mul_one, cubicRoot_cube]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
private def cubicRootBranchEquiv (a : Fin 3 → A) :
    BranchAlgebra (cubicUnitDenominator a) ≃ₐ[A] CubicRootAlgebra a := by
  let s := cubicUnitDenominator a
  let v : Aˣ := 1
  have hv : s 3 = (v : A) := cubicUnitDenominator_last a
  let F := evaluateBranchRadicals s (cubicRoot a) (cubicRoot_unitDenominator_cube a)
  let G := cubicRootLift a (branchRadical s v) (fun i => by
    have h := branchRadical_cube_mul s v hv i
    rw [show s 3 = 1 from cubicUnitDenominator_last a, map_one, mul_one,
      show s i.castSucc = a i from cubicUnitDenominator_castSucc a i] at h
    exact h)
  have hRoots (i : Fin 3) : G (cubicRoot a i) = branchRadical s v i := cubicRootLift_root _ _ _ _
  have hFG : F.comp G = AlgHom.id A (CubicRootAlgebra a) := by
    apply cubicRootHom_ext
    intro i
    change F (G (cubicRoot a i)) = cubicRoot a i
    rw [hRoots]
    exact evaluateBranchRadicals_radical s v hv _ (cubicRoot_unitDenominator_cube a) i
  have hTop : G.range = ⊤ := by
    apply top_unique
    rw [← branchRadicals_adjoin_eq_top s v hv]
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨cubicRoot a i, hRoots i⟩
  have hG : Function.Surjective G := fun x => show x ∈ G.range by rw [hTop]; trivial
  have hGF : G.comp F = AlgHom.id A (BranchAlgebra s) := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hG x
    change G (F (G y)) = G y
    exact congrArg G (AlgHom.congr_fun hFG y)
  exact AlgEquiv.ofAlgHom F G hFG hGF

/-- The basis of cubic root monomials with each exponent in the range
zero through two. -/
def cubicRootMonomialBasis (a : Fin 3 → A) : Module.Basis CoverCharacter A (CubicRootAlgebra a) :=
  .ofRepr ((cubicRootBranchEquiv a).symm.toLinearEquiv.trans (branchAlgebraCoordinates (cubicUnitDenominator a)))

set_option backward.isDefEq.respectTransparency false in
theorem cubicRootMonomialBasis_apply (a : Fin 3 → A) (c : CoverCharacter) :
    cubicRootMonomialBasis a c = ∏ i, cubicRoot a i ^ (c i).val := by
  let s := cubicUnitDenominator a
  change evaluateBranchRadicals s (cubicRoot a) (cubicRoot_unitDenominator_cube a) (branchBasis s c 1) = _
  simp [evaluateBranchRadicals, branchBasis, branchEvaluationMonomial, show s 3 = 1 from cubicUnitDenominator_last a]

end

end Uniruledness.AbelianCover
