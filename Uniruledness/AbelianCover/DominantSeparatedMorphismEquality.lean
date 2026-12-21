import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Equality of maps to a separated scheme on a dense source
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms from a reduced scheme to a separated scheme over a
base are equal if their pullbacks along a dominant morphism are equal.
The equalizer is a closed immersion containing the dense image. -/
theorem separatedMorphism_eq_of_dominant_comp
    {S X Y Z : Scheme.{u}} [IsReduced X]
    (p : X ⟶ S) (q : Y ⟶ S) [IsSeparated q]
    (f g : X ⟶ Y) (hf : f ≫ q = p) (hg : g ≫ q = p)
    (i : Z ⟶ X) [IsDominant i] (h : i ≫ f = i ≫ g) : f = g := by
  let X' := Over.mk p
  let Y' := Over.mk q
  let Z' := Over.mk (i ≫ p)
  letI : IsSeparated Y'.hom := ‹IsSeparated q›
  letI : IsReduced X'.left := ‹IsReduced X›
  let f' : X' ⟶ Y' := Over.homMk f hf
  let g' : X' ⟶ Y' := Over.homMk g hg
  let i' : Z' ⟶ X' := Over.homMk i rfl
  have h' : i' ≫ f' = i' ≫ g' := Over.OverMorphism.ext h
  let k := equalizer.lift i' h'
  let e := equalizer.ι f' g'
  letI : IsClosedImmersion e.left := isClosedImmersion_equalizer_ι_left f' g'
  have hcomp : k.left ≫ e.left = i :=
    congrArg Over.Hom.left (equalizer.lift_ι i' h')
  have hle : Set.range i ⊆ Set.range e.left := by
    rintro x ⟨z,rfl⟩
    exact ⟨k.left z, congrArg (fun m : Z ⟶ X => m z) hcomp⟩
  have hall : Set.range e.left = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← i.denseRange.closure_range, ← e.left.isClosedEmbedding.isClosed_range.closure_eq]
    exact closure_mono hle
  letI : Surjective e.left := ⟨fun x => by
    change x ∈ Set.range e.left
    rw [hall]
    exact Set.mem_univ x⟩
  letI : IsIso e.left := isIso_of_isClosedImmersion_of_surjective e.left
  apply (cancel_epi e.left).mp
  exact congrArg Over.Hom.left (equalizer.condition f' g')

end Uniruledness.AbelianCover
