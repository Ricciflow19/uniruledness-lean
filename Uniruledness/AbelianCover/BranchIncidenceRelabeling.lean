import Uniruledness.AbelianCover.BranchIncidenceCoefficientMap
import Uniruledness.AppendixA.ProjectiveClosedImmersion

/-!
# Permuting the four projective branch coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R : Type u} [CommRing R]

private theorem incidenceEquation_rename (π : Equiv.Perm (Fin 4)) (s : Fin 4 → R)
    (i j : Fin 4) :
    MvPolynomial.rename π (branchIncidenceEquation s (i, j)) =
      branchIncidenceEquation (s ∘ π.symm) (π i, π j) := by
  simp [branchIncidenceEquation]

private theorem incidenceIdeal_rename (π : Equiv.Perm (Fin 4)) (s : Fin 4 → R) :
    (branchIncidenceIdeal (s ∘ π.symm)).toIdeal =
      (branchIncidenceIdeal s).toIdeal.map (MvPolynomial.renameEquiv R π).toRingHom := by
  change Ideal.span (Set.range (branchIncidenceEquation (s ∘ π.symm))) =
    Ideal.map (MvPolynomial.renameEquiv R π).toRingHom (Ideal.span (Set.range (branchIncidenceEquation s)))
  rw [Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    refine ⟨branchIncidenceEquation s (π.symm i, π.symm j), Set.mem_range_self _, ?_⟩
    change MvPolynomial.rename π (branchIncidenceEquation s (π.symm i, π.symm j)) = _
    rw [incidenceEquation_rename, π.apply_symm_apply, π.apply_symm_apply]
  · rintro ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
    exact ⟨(π i, π j), (incidenceEquation_rename π s i j).symm⟩

/-- Renaming the homogeneous variables and the matching branch sections
gives an isomorphism of incidence rings. -/
def branchIncidenceRelabelEquiv (π : Equiv.Perm (Fin 4)) (s : Fin 4 → R) :
    BranchIncidenceRing s ≃ₐ[R] BranchIncidenceRing (s ∘ π.symm) :=
  Ideal.quotientEquivAlg _ _ (MvPolynomial.renameEquiv R π) (incidenceIdeal_rename π s)

/-- The incidence ring isomorphism carries each degree into the same degree. -/
def branchIncidenceRelabelGradedMap (π : Equiv.Perm (Fin 4)) (s : Fin 4 → R) :
    branchIncidenceGrading s →+*ᵍ branchIncidenceGrading (s ∘ π.symm) where
  __ := (branchIncidenceRelabelEquiv π s).toRingHom
  map_mem := by
    intro n a ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact ⟨MvPolynomial.rename π p, MvPolynomial.IsHomogeneous.rename_isHomogeneous hp, rfl⟩

theorem branchIncidenceRelabelGradedMap_coordinate (π : Equiv.Perm (Fin 4)) (s : Fin 4 → R) (i : Fin 4) :
    branchIncidenceRelabelGradedMap π s (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (MvPolynomial.X (π i)) := by
  change Ideal.Quotient.mk _ (MvPolynomial.rename π (MvPolynomial.X i)) = _
  rw [MvPolynomial.rename_X]

/-- Relabeling the branch sections is an isomorphism of the projective incidence schemes. -/
def branchIncidenceRelabelSchemeIso (π : Equiv.Perm (Fin 4)) (s : Fin 4 → R) :
    Proj (branchIncidenceGrading (s ∘ π.symm)) ≅ Proj (branchIncidenceGrading s) :=
  projIsoOfGradedBijective (branchIncidenceRelabelGradedMap π s) (branchIncidenceRelabelEquiv π s).bijective

end

end Uniruledness.AbelianCover
