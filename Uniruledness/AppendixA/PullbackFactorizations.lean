import Uniruledness.AppendixA.OpenFramePullback

/-!
# Comparing pullback factorizations of frames

Pullback through two differently parenthesized factorizations gives the
same comparison. The equality records the choices of isomorphisms needed
for transports of chart frames.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

/-- Compare pullback along a map with pullback through a factorization. -/
noncomputable def pullbackFactorization {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) (h : f ≫ g = k) (M : Z.Modules) :
    (Scheme.Modules.pullback k).obj M ≅ (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) :=
  (Scheme.Modules.pullbackCongr h.symm).app M ≪≫ (Scheme.Modules.pullbackComp f g).symm.app M

set_option backward.isDefEq.respectTransparency false in
theorem pullbackFactorization_assoc {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (e₁ : f ≫ g = fg) (e₂ : g ≫ h = gh) (e₃ : f ≫ gh = fgh) (e₄ : fg ≫ h = fgh)
    (M : Z.Modules) :
    pullbackFactorization f gh fgh e₃ M ≪≫
        (Scheme.Modules.pullback f).mapIso (pullbackFactorization g h gh e₂ M) =
      pullbackFactorization fg h fgh e₄ M ≪≫
        pullbackFactorization f g fg e₁ ((Scheme.Modules.pullback h).obj M) := by
  cases e₁
  cases e₂
  cases e₃
  let F := Scheme.Modules.pullback f
  let p₀ := (Scheme.Modules.pullbackComp f (g ≫ h)).app M
  let p₁ := (Scheme.Modules.pullbackComp g h).app M
  let p₂ := (Scheme.Modules.pullbackComp f g).app ((Scheme.Modules.pullback h).obj M)
  let p₃ := (Scheme.Modules.pullbackComp (f ≫ g) h).app M
  let γ := (Scheme.Modules.pullbackCongr (Category.assoc f g h).symm).app M
  have h₀ : pullbackFactorization f (g ≫ h) (f ≫ g ≫ h) rfl M = p₀.symm := by
    change Iso.refl _ ≪≫ p₀.symm = p₀.symm
    rw [Iso.refl_trans]
  have h₁ : pullbackFactorization g h (g ≫ h) rfl M = p₁.symm := by
    change Iso.refl _ ≪≫ p₁.symm = p₁.symm
    rw [Iso.refl_trans]
  have h₂ : pullbackFactorization f g (f ≫ g) rfl ((Scheme.Modules.pullback h).obj M) = p₂.symm := by
    change Iso.refl _ ≪≫ p₂.symm = p₂.symm
    rw [Iso.refl_trans]
  rw [h₀, h₁, h₂]
  apply Iso.ext
  change p₀.inv ≫ F.map p₁.inv = (γ.hom ≫ p₃.inv) ≫ p₂.inv
  apply (cancel_mono p₂.hom).mp
  apply (cancel_mono p₃.hom).mp
  have hp := congrArg (fun n => n.app M) (Scheme.Modules.pseudofunctor_associativity f g h)
  change p₀.inv ≫ F.map p₁.inv ≫ 𝟙 _ ≫ p₂.hom ≫ p₃.hom = γ.hom at hp
  rw [Category.id_comp] at hp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hp

/-- Pulling a frame back successively through either factorization gives the same frame. -/
theorem pullbackFrame_factorization_assoc {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (e₁ : f ≫ g = fg) (e₂ : g ≫ h = gh) (e₃ : f ≫ gh = fgh) (e₄ : fg ≫ h = fgh)
    {M : Z.Modules} (frame : (Scheme.Modules.pullback h).obj M ≅ structureModule Y) :
    pullbackFactorization f gh fgh e₃ M ≪≫
      pullbackFrame f (pullbackFactorization g h gh e₂ M ≪≫ pullbackFrame g frame) =
      pullbackFactorization fg h fgh e₄ M ≪≫ pullbackFrame fg frame := by
  rw [pullbackFrame_precomp, ← Iso.trans_assoc, pullbackFactorization_assoc f g h fg gh fgh e₁ e₂ e₃ e₄ M,
    Iso.trans_assoc]
  exact congrArg (pullbackFactorization fg h fgh e₄ M ≪≫ ·)
    (pullbackFrame_onFactorization f g fg e₁ frame)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback factorization comparison commutes with module isomorphisms. -/
theorem pullbackFactorization_naturality {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) (h : f ≫ g = k) {M N : Z.Modules} (e : M ≅ N) :
    (Scheme.Modules.pullback k).mapIso e ≪≫ pullbackFactorization f g k h N =
      pullbackFactorization f g k h M ≪≫
        (Scheme.Modules.pullback f).mapIso ((Scheme.Modules.pullback g).mapIso e) := by
  apply Iso.ext
  let F := Scheme.Modules.pullback k
  let A := (Scheme.Modules.pullbackCongr h.symm).hom
  let B := (Scheme.Modules.pullbackComp f g).inv
  let G := Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f
  change F.map e.hom ≫ A.app N ≫ B.app N = A.app M ≫ B.app M ≫ G.map e.hom
  rw [← Category.assoc, A.naturality, Category.assoc, B.naturality]

end Uniruledness.AppendixA
