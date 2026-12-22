import Uniruledness.AbelianCover.ModulePrincipalCoverDescent

/-!
# Localizing intersections with a submodule of rational character vectors
-/

namespace Uniruledness.AbelianCover

variable {A B V : Type*} [CommRing A] [CommRing B] [AddCommGroup V]
variable [Algebra A B] [Module A V] [Module B V] [IsScalarTower A B V]

set_option backward.isDefEq.respectTransparency false in
/-- Inside a module over a principal localization, extending an
intersection with an already localized submodule commutes with
forming that intersection. -/
theorem submodule_span_away_inf_restrictScalars (r : A) [IsLocalization.Away r B]
    (M : Submodule A V) (E : Submodule B V) :
    Submodule.span B ((M ⊓ E.restrictScalars A : Submodule A V) : Set V) =
      Submodule.span B (M : Set V) ⊓ E := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    change x ∈ M ∧ x ∈ E at hx
    exact ⟨Submodule.subset_span hx.1, hx.2⟩
  · intro x hx
    obtain ⟨n, hn⟩ := (submodule_span_localizationAway_mem_iff M r x).mp hx.1
    apply (submodule_span_localizationAway_mem_iff (M ⊓ E.restrictScalars A) r x).mpr
    refine ⟨n, hn, ?_⟩
    change r ^ n • x ∈ E
    rw [← IsScalarTower.algebraMap_smul B (r ^ n) x]
    exact E.smul_mem _ hx.2

end Uniruledness.AbelianCover
