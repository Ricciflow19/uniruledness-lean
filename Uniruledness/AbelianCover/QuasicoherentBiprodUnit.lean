import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# A quasi-coherent sheaf remains quasi-coherent after adjoining a unit summand
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Limits

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Add a free generator and no relations to present a direct sum with
the unit sheaf. -/
def presentationBiprodUnit {M : SheafOfModules.{u} R} (P : M.Presentation) :
    (M ⊞ SheafOfModules.unit R).Presentation := by
  let U := SheafOfModules.unit R
  let G := SheafOfModules.free (R := R) P.generators.I
  let W := SheafOfModules.free (R := R) P.relations.I
  let r : W ⟶ G := (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι _
  let e : SheafOfModules.free (R := R) (P.generators.I ⊕ PUnit.{u + 1}) ≅ G ⨿ U :=
    (SheafOfModules.freeSumIso (R := R) _ _).symm ≪≫ coprod.mapIso (Iso.refl _) (coproductUniqueIso _)
  let p : G ⨿ U ⟶ M ⨿ U := coprod.map P.generators.π (𝟙 U)
  let a := r ≫ coprod.inl ≫ e.inv
  let b := e.hom ≫ p ≫ (biprod.isoCoprod M U).inv
  have hr : r ≫ P.generators.π = 0 := by simp [r]
  have hP : (coprod.inl : G ⟶ G ⨿ U) ≫ p = P.generators.π ≫ coprod.inl := by simp [p]
  have hab : a ≫ b = 0 := by
    calc
      _ = r ≫ ((coprod.inl : G ⟶ G ⨿ U) ≫ p) ≫ (biprod.isoCoprod M U).inv := by
        simp only [a, b, Category.assoc, Iso.inv_hom_id_assoc]
      _ = _ := by rw [hP]; simp only [← Category.assoc, hr, zero_comp]
  refine SheafOfModules.presentationOfIsCokernelFree a b hab ?_
  refine CokernelCofork.IsColimit.ofπ' b hab (fun t ht => ?_)
  let t' := e.inv ≫ t
  have ht' : r ≫ (coprod.inl ≫ t') = 0 := by simpa only [a, t', Category.assoc] using ht
  let t₁ : CokernelCofork r := CokernelCofork.ofπ (coprod.inl ≫ t') ht'
  let z := P.isColimit.desc t₁
  have hz : P.generators.π ≫ z = coprod.inl ≫ t' :=
    P.isColimit.fac t₁ WalkingParallelPair.one
  refine ⟨(biprod.isoCoprod M U).hom ≫ coprod.desc z (coprod.inr ≫ t'), ?_⟩
  have hp : p ≫ coprod.desc z (coprod.inr ≫ t') = t' := by
    apply coprod.hom_ext
    · simp [p, Category.assoc, hz]
    · simp [p, Category.assoc]
  simp [b, Category.assoc, hp, t']

variable [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasBinaryProducts C]

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
theorem quasicoherent_biprod_unit (M : SheafOfModules.{u} R) [M.IsQuasicoherent] :
    (M ⊞ SheafOfModules.unit R).IsQuasicoherent := by
  let P := (inferInstance : M.IsQuasicoherent).nonempty_quasicoherentData.some
  let U := SheafOfModules.unit R
  refine (show (M ⊞ U).QuasicoherentData from
    { I := P.I
      X := P.X
      coversTop := P.coversTop
      presentation := ?_ }).isQuasicoherent
  intro i
  let V := P.X i
  let F := SheafOfModules.overFunctor R V
  letI : F.IsLeftAdjoint := (SheafOfModules.overPushforwardOverAdj (R := R) V).isLeftAdjoint
  let E : (M ⊞ U).over V ≅ (M.over V) ⊞ SheafOfModules.unit (R.over V) :=
    F.mapIso (biprod.isoCoprod M U) ≪≫ (PreservesColimitPair.iso F M U).symm ≪≫
      (biprod.isoCoprod (F.obj M) (F.obj U)).symm
  exact SheafOfModules.Presentation.ofIsIso E.inv (presentationBiprodUnit (P.presentation i))

end

end Uniruledness.AbelianCover
