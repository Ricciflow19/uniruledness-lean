import Uniruledness.AbelianCover.CotangentCechUnitTransitions
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Transition cocycles from local generators of a line bundle
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u v

noncomputable section

section

variable {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]

private def generatorTransition (x y : N)
    (hx : Function.Bijective (fun a : A => a • x))
    (hy : Function.Bijective (fun a : A => a • y)) : Aˣ := by
  let a := Classical.choose (hx.surjective y)
  let b := Classical.choose (hy.surjective x)
  have ha : a • x = y := Classical.choose_spec (hx.surjective y)
  have hb : b • y = x := Classical.choose_spec (hy.surjective x)
  have h : b * a = 1 := hx.injective (by
    change (b * a) • x = (1 : A) • x
    rw [mul_smul, ha, hb, one_smul])
  exact ⟨a, b, (mul_comm a b).trans h, h⟩

private theorem generatorTransition_smul (x y : N)
    (hx : Function.Bijective (fun a : A => a • x))
    (hy : Function.Bijective (fun a : A => a • y)) :
    (generatorTransition x y hx hy : A) • x = y :=
  Classical.choose_spec (hx.surjective y)

end

variable {X : Scheme.{u}} (M : X.Modules)

private def moduleSectionRestriction {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op x

private theorem moduleSectionRestriction_comp {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V) (x : Γ(M, U)) :
    moduleSectionRestriction M g (moduleSectionRestriction M h x) =
      moduleSectionRestriction M (g.trans h) x := by
  unfold moduleSectionRestriction
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl

/-- A section framing a line module on an open, with its induced
generator over every smaller open. -/
structure SchemeLineFrame (U : X.Opens) where
  sectionValue : Γ(M, U)
  isGenerator (V : X.Opens) (h : V ≤ U) :
    Function.Bijective (fun a : Γ(X, V) => a • moduleSectionRestriction M h sectionValue)

section OpenFrame

variable {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
variable (e : M.restrict j ≅ structureModule Y)

private def openModuleFrameSection (V : Y.Opens) : Γ(M, j ''ᵁ V) :=
  (M.restrictAppIso j V).hom (e.inv.app V (1 : Γ(Y, V)))

set_option backward.isDefEq.respectTransparency false in
private theorem openModuleFrameSection_restrict {V W : Y.Opens} (h : V ≤ W) :
    moduleSectionRestriction M (j.image_mono h) (openModuleFrameSection M j e W) =
      openModuleFrameSection M j e V := by
  let i : op W ⟶ op V := (homOfLE h).op
  have hOne : (structureModule Y).presheaf.map i (1 : Γ(Y, W)) = (1 : Γ(Y, V)) :=
    (Y.presheaf.map i).hom.map_one
  have he := ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality i) (1 : Γ(Y, W))
  change (M.restrict j).presheaf.map i (e.inv.app W (1 : Γ(Y, W))) = e.inv.app V (1 : Γ(Y, V))
  simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app, hOne] using he.symm

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem openModuleFrameSection_isGenerator (V : Y.Opens) :
    Function.Bijective (fun a : Γ(X, j ''ᵁ V) => a • openModuleFrameSection M j e V) := by
  let r := (j.appIso V).hom
  let F := (M.restrictAppIso j V).hom
  let G := Scheme.Modules.toPresheaf Y ⋙ (CategoryTheory.evaluation _ _).obj (op V)
  have hE : Function.Bijective (e.inv.app V) :=
    ConcreteCategory.bijective_of_isIso (G.map e.inv)
  have hC (a : Γ(X, j ''ᵁ V)) :
      F (e.inv.app V (r a)) = a • openModuleFrameSection M j e V := by
    have h := Scheme.Modules.Hom.app_smul e.inv (r a) (1 : Γ(Y, V))
    change e.inv.app V (r a * (1 : Γ(Y, V))) = r a • e.inv.app V (1 : Γ(Y, V)) at h
    rw [mul_one] at h
    rw [h]
    exact (M.smul_restrictAppIso_hom_apply j V (r a) (e.inv.app V (1 : Γ(Y, V)))).trans
      (congrArg (· • openModuleFrameSection M j e V) ((j.appIso V).hom_inv_id_apply a))
  have hFun : (fun a : Γ(X, j ''ᵁ V) => a • openModuleFrameSection M j e V) =
      (fun a => F (e.inv.app V (r a))) := funext fun a => (hC a).symm
  rw [hFun]
  exact (ConcreteCategory.bijective_of_isIso F).comp (hE.comp (ConcreteCategory.bijective_of_isIso r))

end OpenFrame

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A geometric trivialization yields the local section generator
used to form the transition cocycle. -/
def schemeLineFrameOfTrivialization (U : X.Opens) (e : M.restrict U.ι ≅ structureModule U.toScheme) :
    SchemeLineFrame M U := by
  let j := U.ι
  let W := j ''ᵁ (⊤ : U.toScheme.Opens)
  let hW : W = U := U.ι_image_top
  let p : op W ⟶ op U := (eqToHom hW.symm).op
  let s := openModuleFrameSection M j e ⊤
  refine ⟨M.presheaf.map p s, fun V h => ?_⟩
  let V' := j ⁻¹ᵁ V
  let T := j ''ᵁ V'
  have hT : T = V := by
    change j ''ᵁ j ⁻¹ᵁ V = V
    rw [j.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr h]
  let q : op T ⟶ op V := (eqToHom hT.symm).op
  let r : op V ⟶ op T := (eqToHom hT).op
  letI : IsIso q := by dsimp [q]; infer_instance
  letI : IsIso r := by dsimp [r]; infer_instance
  let v := openModuleFrameSection M j e V'
  have hSection :
      moduleSectionRestriction M h (M.presheaf.map p s) = M.presheaf.map q v := by
    have hRestrict := openModuleFrameSection_restrict M j e (V := V') (W := ⊤) le_top
    change _ = M.presheaf.map q (openModuleFrameSection M j e V')
    rw [← hRestrict]
    unfold moduleSectionRestriction
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hCoeff (a : Γ(X, V)) : X.presheaf.map q (X.presheaf.map r a) = a := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      show r ≫ q = 𝟙 (op V) from Subsingleton.elim _ _, X.presheaf.map_id, ConcreteCategory.id_apply]
  have hEval (a : Γ(X, V)) :
      M.presheaf.map q (X.presheaf.map r a • v) =
        a • moduleSectionRestriction M h (M.presheaf.map p s) := by
    have hSmul := M.val.map_smul q (X.presheaf.map r a) v
    change M.presheaf.map q (X.presheaf.map r a • v) =
      X.presheaf.map q (X.presheaf.map r a) • M.presheaf.map q v at hSmul
    rw [hCoeff, ← hSection] at hSmul
    exact hSmul
  have hFun : (fun a : Γ(X, V) => a • moduleSectionRestriction M h (M.presheaf.map p s)) =
      (fun a => M.presheaf.map q (X.presheaf.map r a • v)) := funext fun a => (hEval a).symm
  rw [hFun]
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map q)).comp
    ((openModuleFrameSection_isGenerator M j e V').comp
      (ConcreteCategory.bijective_of_isIso (X.presheaf.map r)))

variable {I : Type v} [DecidableEq I] (U : I → X.Opens)
variable (E : ∀ i, SchemeLineFrame M (U i))

private theorem chartIntersection_le {J : Finset I} {i : I} (hi : i ∈ J) : J.inf U ≤ U i :=
  Finset.inf_le hi

private abbrev frameGenerator (i : I) (J : Finset I) (hi : i ∈ J) : Γ(M, J.inf U) :=
  moduleSectionRestriction M (chartIntersection_le U hi) (E i).sectionValue

variable (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K))

private abbrev A := schemeSectionsOver K f

private def lineFrameCoefficient {T : Finset I} (t : CechSectionUnit (A K f) U T) :
    Γ(X, T.inf U) :=
  t.val

set_option backward.isDefEq.respectTransparency false in
private def lineFrameTransition (i j : I) : CechSectionUnit (A K f) U {i, j} := by
  let T : Finset I := {i, j}
  have hi : i ∈ T := by simp [T]
  have hj : j ∈ T := by simp [T]
  change Γ(X, T.inf U)ˣ
  exact generatorTransition (A := Γ(X, T.inf U)) (frameGenerator M U E i T hi)
    (frameGenerator M U E j T hj)
    ((E i).isGenerator (T.inf U) (chartIntersection_le U hi))
    ((E j).isGenerator (T.inf U) (chartIntersection_le U hj))

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lineFrameTransition_restrict_smul (i j : I) {T : Finset I}
    (h : ({i, j} : Finset I) ⊆ T) :
    lineFrameCoefficient U K f (cechSectionUnitRes (A K f) U h (lineFrameTransition M U E K f i j)) •
        frameGenerator M U E i T (h (by simp)) =
      frameGenerator M U E j T (h (by simp)) := by
  let S : Finset I := {i, j}
  let e : T.inf U ≤ S.inf U := Finset.le_inf fun _ hr => Finset.inf_le (h hr)
  let a := lineFrameCoefficient U K f (lineFrameTransition M U E K f i j)
  let x := frameGenerator M U E i S (by simp [S])
  let y := frameGenerator M U E j S (by simp [S])
  have hxy : a • x = y :=
    generatorTransition_smul (A := Γ(X, S.inf U)) x y
      ((E i).isGenerator _ (chartIntersection_le U (J := S) (i := i) (by simp [S])))
      ((E j).isGenerator _ (chartIntersection_le U (J := S) (i := j) (by simp [S])))
  have hMap := congrArg (moduleSectionRestriction M e) hxy
  change M.val.map (homOfLE e).op (a • x) = moduleSectionRestriction M e y at hMap
  rw [M.val.map_smul] at hMap
  change X.presheaf.map (homOfLE e).op a • moduleSectionRestriction M e x =
    moduleSectionRestriction M e y at hMap
  have hCoeff : (X.presheaf.map (homOfLE e).op a : Γ(X, T.inf U)) =
      lineFrameCoefficient U K f (cechSectionUnitRes (A K f) U h (lineFrameTransition M U E K f i j)) :=
    rfl
  rw [hCoeff] at hMap
  simpa only [x, y, frameGenerator, moduleSectionRestriction_comp] using hMap

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transition functions of an actual locally framed module give
a multiplicative Čech cocycle. -/
def schemeLineFrameTransitions : CechUnitTransitions (A K f) U where
  unit := lineFrameTransition M U E K f
  cocycle i j k := by
    let T : Finset I := {i, j, k}
    let a := cechSectionUnitRes (A K f) U (T := T) (by simp [T]) (lineFrameTransition M U E K f i j)
    let b := cechSectionUnitRes (A K f) U (T := T) (by simp [T]) (lineFrameTransition M U E K f j k)
    let d := cechSectionUnitRes (A K f) U (T := T) (by simp [T]) (lineFrameTransition M U E K f i k)
    have ha := lineFrameTransition_restrict_smul M U E K f i j (T := T) (by simp [T])
    have hb := lineFrameTransition_restrict_smul M U E K f j k (T := T) (by simp [T])
    have hd := lineFrameTransition_restrict_smul M U E K f i k (T := T) (by simp [T])
    apply Units.ext
    let x := lineFrameCoefficient U K f a
    let y := lineFrameCoefficient U K f b
    let z := lineFrameCoefficient U K f d
    change x * y = z
    apply ((E i).isGenerator (T.inf U) (chartIntersection_le U (J := T) (i := i) (by simp [T]))).injective
    change (x * y) • frameGenerator M U E i T (by simp [T]) =
      z • frameGenerator M U E i T (by simp [T])
    rw [mul_comm x y, mul_smul]
    exact (congrArg (y • ·) ha).trans (hb.trans hd.symm)

/-- The first cotangent Čech class of a line module with given local frames. -/
def schemeLineFrameChernClass {Index : Type} [DecidableEq Index]
    (V : Index → X.Opens) (F : ∀ i, SchemeLineFrame M (V i)) :
    ModulePresheafCechHOne (schemeCotangentPresheaf K f) V :=
  cotangentCechUnitClass (schemeSectionsOver K f) V (schemeLineFrameTransitions M V F K f)

end

end Uniruledness.AbelianCover
