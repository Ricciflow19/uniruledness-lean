import Uniruledness.AppendixA.PullbackFrames

/-!
# Composition of restriction and pullback comparisons

For open immersions, the comparison to sheaf pullback respects
composition. The proof compares the units of the left adjunctions.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u

private theorem conjugateEquiv_eq_of_unit {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ c, adj₁.unit.app c ≫ β.app (L₁.obj c) = adj₂.unit.app c ≫ R₂.map (α.app c)) :
    conjugateEquiv adj₁ adj₂ α = β := by
  apply NatTrans.ext
  funext d
  have recover (τ : R₁ ⟶ R₂) :
      (adj₁.unit.app (R₁.obj d) ≫ τ.app (L₁.obj (R₁.obj d))) ≫ R₂.map (adj₁.counit.app d) = τ.app d := by
    rw [Category.assoc, ← τ.naturality, ← Category.assoc, adj₁.right_triangle_components]
    exact Category.id_comp (τ.app d)
  exact (recover _).symm.trans
    ((congrArg (· ≫ R₂.map (adj₁.counit.app d))
      ((unit_conjugateEquiv adj₁ adj₂ α (R₁.obj d)).trans (h (R₁.obj d)).symm)).trans (recover β))

set_option backward.isDefEq.respectTransparency false in
private theorem conjugateEquiv_restrictFunctorComp_hom {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] :
    conjugateEquiv ((Scheme.Modules.restrictAdjunction g).comp (Scheme.Modules.restrictAdjunction f))
        (Scheme.Modules.restrictAdjunction (f ≫ g)) (Scheme.Modules.restrictFunctorComp f g).hom =
      (Scheme.Modules.pushforwardComp f g).hom := by
  apply conjugateEquiv_eq_of_unit
  intro M
  rw [Adjunction.comp_unit_app]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let U := unop V
  let W := g ⁻¹ᵁ U
  let T := f ⁻¹ᵁ W
  let he : g ''ᵁ (f ''ᵁ T) = (f ≫ g) ''ᵁ T := by simp
  let a : op U ⟶ op (g ''ᵁ W) := (homOfLE (g.image_preimage_le U)).op
  let b : op (g ''ᵁ W) ⟶ op (g ''ᵁ (f ''ᵁ T)) :=
    (homOfLE (g.image_mono (f.image_preimage_le W))).op
  let c : op U ⟶ op ((f ≫ g) ''ᵁ T) := (homOfLE ((f ≫ g).image_preimage_le U)).op
  let d : op ((f ≫ g) ''ᵁ T) ⟶ op (g ''ᵁ (f ''ᵁ T)) := (eqToHom he).op
  have hmaps : M.presheaf.map a ≫ M.presheaf.map b = M.presheaf.map c ≫ M.presheaf.map d := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg M.presheaf.map (Subsingleton.elim (a ≫ b) (c ≫ d))
  change M.presheaf.map b (M.presheaf.map a x) = M.presheaf.map d (M.presheaf.map c x)
  exact congrArg (fun m : Γ(M, U) ⟶ Γ(M, g ''ᵁ (f ''ᵁ T)) => m x) hmaps

private theorem conjugateEquiv_restrictFunctorIsoPullback_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f) (Scheme.Modules.restrictAdjunction f)
        (Scheme.Modules.restrictFunctorIsoPullback f).hom = 𝟙 _ := by
  apply conjugateEquiv_eq_of_unit
  intro M
  rw [NatTrans.id_app]
  exact (Category.comp_id _).trans ((Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction f) (Scheme.Modules.pullbackPushforwardAdjunction f) M).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The open-restriction comparisons commute with the composition isomorphisms. -/
theorem restrictFunctorIsoPullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctorComp f g).hom ≫
        Functor.whiskerLeft (Scheme.Modules.restrictFunctor g) (Scheme.Modules.restrictFunctorIsoPullback f).hom ≫
        Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom (Scheme.Modules.pullback f) =
      (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom ≫ (Scheme.Modules.pullbackComp f g).inv := by
  let rf := Scheme.Modules.restrictAdjunction f
  let rg := Scheme.Modules.restrictAdjunction g
  let pf := Scheme.Modules.pullbackPushforwardAdjunction f
  let pg := Scheme.Modules.pullbackPushforwardAdjunction g
  let rest := Scheme.Modules.restrictAdjunction (f ≫ g)
  let pull := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let α := (Scheme.Modules.restrictFunctorComp f g).hom
  let i₁ := Functor.whiskerLeft (Scheme.Modules.restrictFunctor g)
    (Scheme.Modules.restrictFunctorIsoPullback f).hom
  let i₂ := Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom (Scheme.Modules.pullback f)
  let j := (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom
  let κ := (Scheme.Modules.pullbackComp f g).inv
  change α ≫ i₁ ≫ i₂ = j ≫ κ
  have hα : conjugateEquiv (rg.comp rf) rest α = (Scheme.Modules.pushforwardComp f g).hom :=
    conjugateEquiv_restrictFunctorComp_hom f g
  have hi₁ : conjugateEquiv (rg.comp pf) (rg.comp rf) i₁ = 𝟙 _ := by
    change conjugateEquiv (rg.comp pf) (rg.comp rf) (Functor.whiskerLeft _
      (Scheme.Modules.restrictFunctorIsoPullback f).hom) = _
    rw [conjugateEquiv_whiskerLeft, conjugateEquiv_restrictFunctorIsoPullback_hom]
    apply NatTrans.ext
    funext M
    exact (Scheme.Modules.pushforward g).map_id ((Scheme.Modules.pushforward f).obj M)
  have hi₂ : conjugateEquiv (pg.comp pf) (rg.comp pf) i₂ = 𝟙 _ := by
    change conjugateEquiv (pg.comp pf) (rg.comp pf) (Functor.whiskerRight
      (Scheme.Modules.restrictFunctorIsoPullback g).hom _) = _
    rw [conjugateEquiv_whiskerRight, conjugateEquiv_restrictFunctorIsoPullback_hom]
    rfl
  have hj : conjugateEquiv pull rest j = 𝟙 _ := conjugateEquiv_restrictFunctorIsoPullback_hom (f ≫ g)
  have hκ : conjugateEquiv (pg.comp pf) pull κ = (Scheme.Modules.pushforwardComp f g).hom :=
    Scheme.Modules.conjugateEquiv_pullbackComp_inv f g
  apply (conjugateEquiv (pg.comp pf) rest).injective
  rw [← conjugateEquiv_comp (pg.comp pf) (rg.comp rf) rest (i₁ ≫ i₂) α,
    ← conjugateEquiv_comp (pg.comp pf) (rg.comp pf) (rg.comp rf) i₂ i₁,
    ← conjugateEquiv_comp (pg.comp pf) pull rest κ j,
    hi₂, hi₁, hα, hκ, hj, Category.id_comp, Category.id_comp, Category.comp_id]

end Uniruledness.AppendixA
