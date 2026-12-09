import Uniruledness.AbelianCover.BranchFrameChange

/-!
# Diagonal actions on the character algebra
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R : Type*} [CommRing R]

private def characterFunctionCoordinates (s : Fin 4 → R) : BranchAlgebra s ≃ₗ[R] (CoverCharacter → R) :=
  (branchAlgebraCoordinates s).trans (Finsupp.linearEquivFunOnFinite R R CoverCharacter)

private def branchCharacterActionLinear (s : Fin 4 → R) (χ : Multiplicative CoverCharacter →* Rˣ) :
    BranchAlgebra s ≃ₗ[R] BranchAlgebra s :=
  (characterFunctionCoordinates s).trans ((LinearEquiv.piCongrRight
    (fun a : CoverCharacter => DistribMulAction.toLinearEquiv R R (χ (Multiplicative.ofAdd a)))).trans
      (characterFunctionCoordinates s).symm)

private theorem branchCharacterActionLinear_coordinate (s : Fin 4 → R)
    (χ : Multiplicative CoverCharacter →* Rˣ) (x : BranchAlgebra s) (a : CoverCharacter) :
    branchAlgebraCoordinates s (branchCharacterActionLinear s χ x) a =
      (χ (Multiplicative.ofAdd a) : R) * branchAlgebraCoordinates s x a := by
  change characterFunctionCoordinates s (branchCharacterActionLinear s χ x) a = _
  simp only [branchCharacterActionLinear, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.piCongrRight_apply]
  rfl

private theorem branchCharacterActionLinear_basis (s : Fin 4 → R)
    (χ : Multiplicative CoverCharacter →* Rˣ) (a : CoverCharacter) (r : R) :
    branchCharacterActionLinear s χ (branchBasis s a r) =
      branchBasis s a ((χ (Multiplicative.ofAdd a) : R) * r) := by
  apply (branchAlgebraCoordinates s).injective
  apply Finsupp.ext
  intro b
  rw [branchCharacterActionLinear_coordinate]
  change ((χ (Multiplicative.ofAdd b) : R) * (Finsupp.single a r : CoverCharacter →₀ R) b) =
    (Finsupp.single a ((χ (Multiplicative.ofAdd a) : R) * r) : CoverCharacter →₀ R) b
  by_cases h : b = a
  · subst b
    simp
  · simp [Finsupp.single_apply, h, Ne.symm h]

/-- A unit-valued character acts diagonally on the branch algebra.
The action preserves the carry factors in the multiplication. -/
def branchCharacterAction (s : Fin 4 → R) (χ : Multiplicative CoverCharacter →* Rˣ) :
    BranchAlgebra s ≃ₐ[R] BranchAlgebra s := by
  let e := branchCharacterActionLinear s χ
  refine { e.toAddEquiv with
    map_mul' := branchAlgebra_map_mul_of_basis s s e.toAddEquiv.toAddMonoidHom ?_
    commutes' := ?_ }
  · intro a b r q
    change e (branchBasis s a r * branchBasis s b q) = e (branchBasis s a r) * e (branchBasis s b q)
    simp only [e, branchBasis_mul, branchCharacterActionLinear_basis]
    apply congrArg (branchBasis s (a + b))
    have h : χ (Multiplicative.ofAdd (a + b)) =
        χ (Multiplicative.ofAdd a) * χ (Multiplicative.ofAdd b) := map_mul χ _ _
    rw [h, Units.val_mul]
    ring
  · intro r
    change branchCharacterActionLinear s χ (branchBasis s 0 r) = branchBasis s 0 r
    rw [branchCharacterActionLinear_basis]
    change branchBasis s 0 ((χ 1 : R) * r) = branchBasis s 0 r
    simp

theorem branchCharacterAction_coordinate (s : Fin 4 → R)
    (χ : Multiplicative CoverCharacter →* Rˣ) (x : BranchAlgebra s) (a : CoverCharacter) :
    branchAlgebraCoordinates s (branchCharacterAction s χ x) a =
      (χ (Multiplicative.ofAdd a) : R) * branchAlgebraCoordinates s x a :=
  branchCharacterActionLinear_coordinate s χ x a

theorem branchCharacterAction_basis (s : Fin 4 → R)
    (χ : Multiplicative CoverCharacter →* Rˣ) (a : CoverCharacter) (r : R) :
    branchCharacterAction s χ (branchBasis s a r) =
      branchBasis s a ((χ (Multiplicative.ofAdd a) : R) * r) :=
  branchCharacterActionLinear_basis s χ a r

/-- The actions on character summands agree under a change of the
trivialization of the common branch line bundle. -/
theorem branchCharacterAction_frameChange (s : Fin 4 → R) (v : Rˣ)
    (χ : Multiplicative CoverCharacter →* Rˣ) (x : BranchAlgebra s) :
    branchFrameEquiv s v (branchCharacterAction s χ x) =
      branchCharacterAction (scaleBranchSections s v) χ (branchFrameEquiv s v x) := by
  apply (branchAlgebraCoordinates (scaleBranchSections s v)).injective
  apply Finsupp.ext
  intro a
  simp only [branchFrameEquiv_coordinate, branchCharacterAction_coordinate]
  ring

end

end Uniruledness.AbelianCover
