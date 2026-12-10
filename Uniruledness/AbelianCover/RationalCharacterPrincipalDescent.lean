import Uniruledness.AbelianCover.ModulePrincipalLocalizationIntersection

/-!
# Comparing rational character lattices by principal localization
-/

namespace Uniruledness.AbelianCover

variable {A V W : Type*} [CommRing A] [AddCommGroup V] [AddCommGroup W]
variable [Module A V] [Module A W]

set_option backward.isDefEq.respectTransparency false in
/-- For a map linear over the localized ring, localizing the image of
a lattice gives the image of the localized lattice. -/
theorem submodule_span_map_restrictScalars {B : Type*} [CommRing B] [Algebra A B]
    [Module B V] [Module B W] [IsScalarTower A B V] [IsScalarTower A B W]
    (f : V →ₗ[B] W) (M : Submodule A V) :
    Submodule.span B ((M.map (f.restrictScalars A)) : Set W) =
      (Submodule.span B (M : Set V)).map f := by
  rw [Submodule.map_span] <;> rfl

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two rational lattices agree if their left and right descriptions
agree on a principal cover. The left description is the intersection
of a regular lattice with a rational weight space, and the right
description is the image of the logarithmic lattice. -/
theorem rationalCharacterLattice_eq_of_principalCover
    (M E : Submodule A W) (N : Submodule A V) (p : V →ₗ[A] W)
    (s : Set A) (hCover : Ideal.span s = ⊤)
    (hLocal : ∀ r ∈ s, ∀ x : W,
      (∃ n : ℕ, r ^ n • x ∈ M ∧ r ^ n • x ∈ E) ↔
        ∃ n : ℕ, r ^ n • x ∈ N.map p) :
    M ⊓ E = N.map p := by
  apply submodule_eq_of_principal_cover _ _ s hCover
  intro r hr x
  exact hLocal r hr x

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The localized equality between the regular weight lattice and
the image of the logarithmic lattice implies the denominator test
used for descent. -/
theorem rationalCharacterLattice_denominator_iff {B : Type*} [CommRing B] [Algebra A B]
    [Module B V] [Module B W] [IsScalarTower A B V] [IsScalarTower A B W]
    (r : A) [IsLocalization.Away r B] (M : Submodule A W) (E : Submodule B W)
    (N : Submodule A V) (p : V →ₗ[B] W)
    (h : Submodule.span B (M : Set W) ⊓ E = (Submodule.span B (N : Set V)).map p)
    (x : W) :
    (∃ n : ℕ, r ^ n • x ∈ M ∧ r ^ n • x ∈ E.restrictScalars A) ↔
      ∃ n : ℕ, r ^ n • x ∈ N.map (p.restrictScalars A) := by
  have hm := submodule_span_localizationAway_mem_iff
    (B := B) (M ⊓ E.restrictScalars A) r x
  rw [submodule_span_away_inf_restrictScalars r M E, h, ← submodule_span_map_restrictScalars] at hm
  exact hm.symm.trans (submodule_span_localizationAway_mem_iff (B := B) _ r x)

end Uniruledness.AbelianCover
