import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections of a scheme module over an open cover

Global sections correspond to compatible families on the opens of the
cover. This formulation uses the actual open sets of the scheme.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} (M : X.Modules) {ι : Type*} (U : ι → X.Opens)

/-- Restrict a section to all the opens of a cover. -/
noncomputable def restrictGlobalSection (x : Γ(M, ⊤)) (i : ι) : Γ(M, U i) :=
  M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op x

theorem restrictGlobalSection_compatible (x : Γ(M, ⊤)) :
    TopCat.Presheaf.IsCompatible M.presheaf U (restrictGlobalSection M U x) := by
  intro i j
  simp_rw [restrictGlobalSection, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 2

/-- Sections over the whole scheme are uniquely determined by compatible chart sections. -/
noncomputable def globalSectionsEquivCover (hU : iSup U = ⊤) :
    Γ(M, ⊤) ≃ {x : ∀ i, Γ(M, U i) // TopCat.Presheaf.IsCompatible M.presheaf U x} := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  let ρ (i : ι) : U i ⟶ ⊤ := homOfLE le_top
  have hcover : (⊤ : X.Opens) ≤ iSup U := hU.ge
  refine Equiv.ofBijective (fun x => ⟨restrictGlobalSection M U x, restrictGlobalSection_compatible M U x⟩)
    ⟨?_, ?_⟩
  · intro x y h
    apply F.eq_of_locally_eq' U ⊤ ρ hcover
    intro i
    exact congrArg (fun a : {x : ∀ i, Γ(M, U i) // TopCat.Presheaf.IsCompatible M.presheaf U x} => a.val i) h
  · intro a
    obtain ⟨x, hx, _⟩ := F.existsUnique_gluing' U ⊤ ρ hcover a.val a.property
    exact ⟨x, Subtype.ext (funext hx)⟩

end Uniruledness.AppendixA
