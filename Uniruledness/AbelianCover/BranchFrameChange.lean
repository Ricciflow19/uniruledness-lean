import Uniruledness.AbelianCover.BranchAlgebraBaseChange

/-!
# Changing the common trivialization of the four branch sections
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

/-- The coordinates of the four sections change by the same unit. -/
def scaleBranchSections (s : Fin 4 → R) (v : Rˣ) : Fin 4 → R :=
  fun i => (v : R) * s i

private theorem branchFactor_scale (s : Fin 4 → R) (v : Rˣ) (a b : CoverCharacter) :
    branchFactor (scaleBranchSections s v) a b =
      (v : R) ^ (∑ i, branchCarry a b i) * branchFactor s a b := by
  simp [branchFactor, scaleBranchSections, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private def frameWeight (v : Rˣ) (a : CoverCharacter) : Rˣ :=
  v⁻¹ ^ characterDegree a

private theorem frameWeight_carry (v : Rˣ) (a b : CoverCharacter) :
    frameWeight v a * frameWeight v b * v ^ (∑ i, branchCarry a b i) = frameWeight v (a + b) := by
  rw [frameWeight, frameWeight, frameWeight, ← pow_add, characterDegree_add_carry,
    pow_add, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]

private def frameCoordinates (s : Fin 4 → R) : BranchAlgebra s ≃ₗ[R] (CoverCharacter → R) :=
  (branchAlgebraCoordinates s).trans (Finsupp.linearEquivFunOnFinite R R CoverCharacter)

private def branchFrameLinearEquiv (s : Fin 4 → R) (v : Rˣ) :
    BranchAlgebra s ≃ₗ[R] BranchAlgebra (scaleBranchSections s v) :=
  (frameCoordinates s).trans
    ((LinearEquiv.piCongrRight (fun a : CoverCharacter =>
      DistribMulAction.toLinearEquiv R R (frameWeight v a))).trans
      (frameCoordinates (scaleBranchSections s v)).symm)

private theorem branchFrameLinearEquiv_basis (s : Fin 4 → R) (v : Rˣ) (a : CoverCharacter) (r : R) :
    branchFrameLinearEquiv s v (branchBasis s a r) =
      branchBasis (scaleBranchSections s v) a ((frameWeight v a : R) * r) := by
  apply (frameCoordinates (scaleBranchSections s v)).injective
  funext b
  simp only [branchFrameLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.piCongrRight_apply]
  change frameWeight v b • (Finsupp.single a r : CoverCharacter →₀ R) b =
    (Finsupp.single a ((frameWeight v a : R) * r) : CoverCharacter →₀ R) b
  by_cases h : b = a
  · subst b
    simp [Units.smul_def, smul_eq_mul]
  · simp [Finsupp.single_apply, h, Ne.symm h]

/-- Rescaling the branch sections changes the character basis by inverse powers of the
same unit. The carry identity makes this map multiplicative. -/
def branchFrameEquiv (s : Fin 4 → R) (v : Rˣ) :
    BranchAlgebra s ≃ₐ[R] BranchAlgebra (scaleBranchSections s v) := by
  let e := branchFrameLinearEquiv s v
  refine
    { e.toAddEquiv with
      map_mul' := branchAlgebra_map_mul_of_basis s (scaleBranchSections s v)
        e.toAddEquiv.toAddMonoidHom ?_
      commutes' := ?_ }
  · intro a b r q
    change e (branchBasis s a r * branchBasis s b q) = e (branchBasis s a r) * e (branchBasis s b q)
    simp only [e, branchBasis_mul, branchFrameLinearEquiv_basis, branchFactor_scale]
    apply congrArg (branchBasis (scaleBranchSections s v) (a + b))
    have h := congrArg (fun z : Rˣ => (z : R)) (frameWeight_carry v a b)
    push_cast at h
    rw [← h]
    ring
  · intro r
    change e (branchBasis s 0 r) = branchBasis (scaleBranchSections s v) 0 r
    have hz : characterDegree 0 = 0 := by decide
    rw [show e = branchFrameLinearEquiv s v from rfl, branchFrameLinearEquiv_basis]
    simp [frameWeight, hz]

theorem branchFrameEquiv_basis (s : Fin 4 → R) (v : Rˣ) (a : CoverCharacter) (r : R) :
    branchFrameEquiv s v (branchBasis s a r) =
      branchBasis (scaleBranchSections s v) a ((↑(v⁻¹) : R) ^ characterDegree a * r) := by
  change branchFrameLinearEquiv s v (branchBasis s a r) = _
  rw [branchFrameLinearEquiv_basis]
  simp [frameWeight]

theorem branchFrameEquiv_coordinate (s : Fin 4 → R) (v : Rˣ) (x : BranchAlgebra s)
    (a : CoverCharacter) :
    branchAlgebraCoordinates (scaleBranchSections s v) (branchFrameEquiv s v x) a =
      ((v⁻¹ : Rˣ) : R) ^ characterDegree a * branchAlgebraCoordinates s x a := by
  change frameCoordinates (scaleBranchSections s v) (branchFrameLinearEquiv s v x) a = _
  simp only [branchFrameLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.piCongrRight_apply]
  rfl

end

end Uniruledness.AbelianCover
