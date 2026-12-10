import Mathlib.CategoryTheory.Iso

/-!
# Natural equivalences between covariant representable functors
-/

namespace Uniruledness.AbelianCover

open CategoryTheory

variable {C : Type*} [Category C] {X Y : C}

/-- Recover the isomorphism representing a natural equivalence of Hom
sets, with its forward map explicitly evaluated at the identity. -/
def representableHomEquivIso (E : ∀ M : C, (X ⟶ M) ≃ (Y ⟶ M))
    (hE : ∀ {M N : C} (g : X ⟶ M) (p : M ⟶ N), E N (g ≫ p) = E M g ≫ p) :
    Y ≅ X where
  hom := E X (𝟙 X)
  inv := (E Y).symm (𝟙 Y)
  hom_inv_id := by
    let i := (E Y).symm (𝟙 Y)
    have h := hE (𝟙 X) i
    rw [Category.id_comp] at h
    exact h.symm.trans (Equiv.apply_symm_apply (E Y) _)
  inv_hom_id := by
    let h := E X (𝟙 X)
    let i := (E Y).symm (𝟙 Y)
    have hi : E Y i = 𝟙 Y := Equiv.apply_symm_apply (E Y) _
    apply (E X).injective
    change E X (i ≫ h) = h
    rw [hE, hi, Category.id_comp]

end Uniruledness.AbelianCover
