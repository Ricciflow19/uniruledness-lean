import Uniruledness.AbelianCover.SchemeCanonicalCubePresheaf
import Uniruledness.AbelianCover.SchemeModuleSheafificationBasis
import Uniruledness.AppendixA.StructureSheafUnits

/-!
# From a canonical presheaf frame to a line module trivialization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)

private abbrev P := schemeCanonicalCubePresheaf K f n

/-- A canonical cube section over the whole scheme acts by scalar
multiplication after restriction to each open. -/
def schemeCanonicalCubeFramePresheafHom (s : (P K f n).obj (op (⊤ : X.Opens))) :
    (structureModule X).val ⟶ P K f n :=
  (P K f n).unitHomEquiv.symm <| (P K f n).sectionsMk
    (fun U => (P K f n).map (homOfLE (le_top : unop U ≤ ⊤)).op s) (by
      intro U V j
      change (P K f n).map j ((P K f n).map (homOfLE (le_top : unop U ≤ ⊤)).op s) = _
      rw [← (P K f n).map_comp_apply] <;>
        exact congrArg (fun k : op (⊤ : X.Opens) ⟶ V => (P K f n).map k s) (Subsingleton.elim _ _))

theorem schemeCanonicalCubeFramePresheafHom_app (s : (P K f n).obj (op (⊤ : X.Opens)))
    (U : X.Opens) (a : Γ(X, U)) :
    (schemeCanonicalCubeFramePresheafHom K f n s).app (op U) a =
      a • (P K f n).map (homOfLE (le_top : U ≤ ⊤)).op s := rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A canonical cube presheaf section which generates on an open
basis trivializes the actual sheafified canonical line. -/
def schemeCanonicalCube_trivializationOfPresheafFrame {B : Set X.Opens} (hB : Opens.IsBasis B)
    (s : (P K f n).obj (op (⊤ : X.Opens)))
    (h : ∀ U ∈ B, Function.Bijective (fun a : Γ(X, U) =>
      a • (P K f n).map (homOfLE (le_top : U ≤ ⊤)).op s)) :
    structureModule X ≅ schemeCanonicalCube K f n := by
  let R := X.ringCatSheaf
  let F := PresheafOfModules.sheafification (R := R) (𝟙 R.obj)
  let α := schemeCanonicalCubeFramePresheafHom K f n s
  let η := (PresheafOfModules.sheafificationAdjunction (R := R) (𝟙 R.obj)).counit.app (structureModule X)
  letI : IsIso (F.map α) := schemeModule_sheafification_isIso_of_basis hB α (fun U hU => h U hU)
  exact (asIso η).symm ≪≫ asIso (F.map α)

set_option maxHeartbeats 9700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual line trivialization sends each coefficient to the
sheafification of its multiple of the restricted chosen frame. -/
theorem schemeCanonicalCube_trivializationOfPresheafFrame_apply {B : Set X.Opens} (hB : Opens.IsBasis B)
    (s : (P K f n).obj (op (⊤ : X.Opens)))
    (h : ∀ U ∈ B, Function.Bijective (fun a : Γ(X, U) =>
      a • (P K f n).map (homOfLE (le_top : U ≤ ⊤)).op s))
    (U : X.Opens) (a : Γ(X, U)) :
    (schemeCanonicalCube_trivializationOfPresheafFrame K f n hB s h).hom.app U a =
      ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).unit.app
        (P K f n)).app (op U) (a • (P K f n).map (homOfLE (le_top : U ≤ ⊤)).op s) := by
  let R := X.ringCatSheaf
  let adj := PresheafOfModules.sheafificationAdjunction (R := R) (𝟙 R.obj)
  let F := PresheafOfModules.sheafification (R := R) (𝟙 R.obj)
  let G := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let O := structureModule X
  let α := schemeCanonicalCubeFramePresheafHom K f n s
  let ψ := schemeCanonicalCube_trivializationOfPresheafFrame K f n hB s h
  have hη : adj.unit.app O.val = inv (G.map (adj.counit.app O)) := by
    apply (cancel_mono (G.map (adj.counit.app O))).mp
    have hTriangle : adj.unit.app O.val ≫ G.map (adj.counit.app O) = 𝟙 O.val :=
      adj.right_triangle_components O
    exact hTriangle.trans (IsIso.inv_hom_id (G.map (adj.counit.app O))).symm
  have hΨ : ψ.hom.val = α ≫ adj.unit.app (P K f n) := by
    calc
      _ = inv (G.map (adj.counit.app O)) ≫ G.map (F.map α) := by
        change G.map (inv (adj.counit.app O) ≫ F.map α) = _
        rw [Functor.map_comp, Functor.map_inv]
      _ = _ := by
        rw [← hη]
        exact (adj.unit.naturality α).symm
  change ψ.hom.val.app (op U) a = _
  rw [hΨ, PresheafOfModules.comp_app, ModuleCat.comp_apply, schemeCanonicalCubeFramePresheafHom_app] <;> rfl

end

end Uniruledness.AbelianCover
