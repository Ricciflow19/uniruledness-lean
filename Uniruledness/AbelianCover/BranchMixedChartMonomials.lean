import Uniruledness.AbelianCover.BranchMixedChartRootCoordinates

/-!
# Comparing branch character sections with the root monomials on a mixed chart
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the local cubic model, a branch basis section is the relabeled
root monomial multiplied by the appropriate power of the denominator unit. -/
theorem branchMixedModelEquiv_basis (s : Fin 4 → A) (π : Equiv.Perm (Fin 4))
    (v : Aˣ) (hv : s (π 3) = (v : A)) (c : CoverCharacter) (r : A) :
    let a := branchLocalRatio (s ∘ π) v
    let P := CubicRootAlgebra a
    branchMixedModelEquiv s π v hv (branchBasis s c r) =
      algebraMap A P r * ((algebraMap A P (v : A)) ^ characterDegree c *
        ∏ i, cubicRoot a i ^ (branchCharacterRelabel π c i).val) := by
  let t := s ∘ π
  let a := branchLocalRatio t v
  let P := CubicRootAlgebra a
  let e := branchMixedModelEquiv s π v hv
  let ρ := branchAlgebraRelabelEquiv s π
  let F := e.toAlgHom.comp ρ.symm.toAlgHom
  have hRatio (i : Fin 3) : cubicRoot a i ^ 3 * algebraMap A P (t 3) = algebraMap A P (t i.castSucc) := by
    rw [cubicRoot_cube, ← map_mul]
    change algebraMap A P (a i * t 3) = _
    have hInv : (↑(v⁻¹) : A) * t 3 = 1 := by
      rw [show t 3 = (v : A) from hv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hCancel : a i * t 3 = t i.castSucc := by
      change ((↑(v⁻¹) : A) * t i.castSucc) * t 3 = t i.castSucc
      rw [mul_right_comm, hInv, one_mul]
    rw [hCancel]
  let G := evaluateBranchRadicals t (cubicRoot a) hRatio
  have hEq (x : BranchAlgebra t) : F x = G x := by
    have hx : x ∈ Algebra.adjoin A (Set.range (branchRadical t v)) := by
      rw [branchRadicals_adjoin_eq_top t v hv]
      trivial
    refine Algebra.adjoin_induction (p := fun x _ => F x = G x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      have hInv := branchMixedModelEquiv_symm_root s π v hv i
      change e (ρ.symm (branchRadical t v i)) = G (branchRadical t v i)
      rw [← hInv, AlgEquiv.apply_symm_apply]
      exact (evaluateBranchRadicals_radical t v hv _ hRatio i).symm
    · intro a
      rw [F.commutes, G.commutes]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro x y _ _ hx hy
      rw [map_mul, map_mul, hx, hy]
  have hRelabel := hEq (ρ (branchBasis s c r))
  change e (ρ.symm (ρ (branchBasis s c r))) = G (ρ (branchBasis s c r)) at hRelabel
  rw [AlgEquiv.symm_apply_apply, branchAlgebraRelabelEquiv_basis] at hRelabel
  refine hRelabel.trans ?_
  simp [G, evaluateBranchRadicals, branchBasis, branchEvaluationMonomial, show t 3 = (v : A) from hv,
    characterDegree_relabel] <;> exact Algebra.smul_def r _

end

end Uniruledness.AbelianCover
