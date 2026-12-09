import Uniruledness.AbelianCover.BranchAlgebraBaseChange

/-!
# Transport of the branch algebra under a coefficient-ring isomorphism
-/

namespace Uniruledness.AbelianCover

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem branchAlgebraMap_surjective (f : A →+* B)
    (hf : Function.Surjective f) (s : Fin 4 → A) :
    Function.Surjective (branchAlgebraMap f s) := by
  intro y
  choose x hx using fun a : CoverCharacter => hf (branchAlgebraCoordinates (f ∘ s) y a)
  refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
  apply (branchAlgebraCoordinates (f ∘ s)).injective
  apply Finsupp.ext
  intro a
  rw [branchAlgebraMap_coordinate]
  have h := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x) a
  change f ((Finsupp.equivFunOnFinite.symm x : CoverCharacter →₀ A) a) = _
  rw [show (Finsupp.equivFunOnFinite.symm x : CoverCharacter →₀ A) a = x a from h]
  exact hx a

/-- An isomorphism of the coefficient rings transports the character algebra. -/
noncomputable def branchAlgebraMapRingEquiv (e : A ≃+* B) (s : Fin 4 → A) :
    BranchAlgebra s ≃+* BranchAlgebra (e ∘ s) :=
  RingEquiv.ofBijective (branchAlgebraMap e.toRingHom s)
    ⟨branchAlgebraMap_injective _ _ e.injective, branchAlgebraMap_surjective _ e.surjective _⟩

theorem branchAlgebraMapRingEquiv_algebraMap (e : A ≃+* B) (s : Fin 4 → A) (a : A) :
    branchAlgebraMapRingEquiv e s (algebraMap A (BranchAlgebra s) a) =
      algebraMap B (BranchAlgebra (e ∘ s)) (e a) :=
  branchAlgebraMap_algebraMap e.toRingHom s a

end Uniruledness.AbelianCover
