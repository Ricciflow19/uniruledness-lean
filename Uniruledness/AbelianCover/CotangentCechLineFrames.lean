import Uniruledness.AbelianCover.CotangentCechUnitTransitions
import Uniruledness.AppendixA.FrameFactorizations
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

/-- Restrict a module section along an inclusion of opens. -/
def moduleSectionRestriction {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op x

theorem moduleSectionRestriction_comp {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V) (x : Γ(M, U)) :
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

/-- A local frame restricts to a frame on any smaller open. -/
def SchemeLineFrame.restrict {U V : X.Opens} (E : SchemeLineFrame M U) (h : V ≤ U) :
    SchemeLineFrame M V where
  sectionValue := moduleSectionRestriction M h E.sectionValue
  isGenerator W e := by
    rw [moduleSectionRestriction_comp]
    exact E.isGenerator W (e.trans h)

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
private def schemeLineFrameOnImage {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (U : X.Opens) (hTop : j ''ᵁ (⊤ : Y.Opens) = U)
    (e : M.restrict j ≅ structureModule Y) : SchemeLineFrame M U := by
  let W := j ''ᵁ (⊤ : Y.Opens)
  let hW : W = U := hTop
  have hRange : j.opensRange = U := j.image_top_eq_opensRange.symm.trans hW
  let p : op W ⟶ op U := (eqToHom hW.symm).op
  let s := openModuleFrameSection M j e ⊤
  refine ⟨M.presheaf.map p s, fun V h => ?_⟩
  let V' := j ⁻¹ᵁ V
  let T := j ''ᵁ V'
  have hT : T = V := by
    change j ''ᵁ j ⁻¹ᵁ V = V
    rw [j.image_preimage_eq_opensRange_inf, hRange, inf_eq_right.mpr h]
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

/-- A geometric trivialization yields the local section generator
used to form the transition cocycle. -/
def schemeLineFrameOfOpenImmersionTrivialization {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (e : M.restrict j ≅ structureModule Y) : SchemeLineFrame M j.opensRange :=
  schemeLineFrameOnImage M j j.opensRange j.image_top_eq_opensRange e

/-- A trivialization on an open gives a section framing the module there. -/
def schemeLineFrameOfTrivialization (U : X.Opens) (e : M.restrict U.ι ≅ structureModule U.toScheme) :
    SchemeLineFrame M U :=
  schemeLineFrameOnImage M U.ι U U.ι_image_top e

theorem schemeLineFrameOfTrivialization_sectionValue (U : X.Opens)
    (e : M.restrict U.ι ≅ structureModule U.toScheme) :
    (schemeLineFrameOfTrivialization M U e).sectionValue =
      M.presheaf.map (eqToHom U.ι_image_top.symm).op
        (e.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))) :=
  rfl

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeLineFrameOfOpenImmersionTrivialization_restrict_factorization
    {Y Z : Scheme.{u}} (g : Z ⟶ Y) (j : Y ⟶ X) (q : Z ⟶ X)
    [IsOpenImmersion g] [IsOpenImmersion j] [IsOpenImmersion q] (h : g ≫ j = q)
    (E : M.restrict j ≅ structureModule Y) (hRange : q.opensRange ≤ j.opensRange) :
    moduleSectionRestriction M hRange (schemeLineFrameOfOpenImmersionTrivialization M j E).sectionValue =
      (schemeLineFrameOfOpenImmersionTrivialization M q
        (restrictionFactorization g j q h M ≪≫ restrictFrame g E)).sectionValue := by
  let A := restrictionFactorization g j q h M
  let B := restrictFrame g E
  let D := A ≪≫ B
  let W := g ''ᵁ (⊤ : Z.Opens)
  let s := openModuleFrameSection M j E ⊤
  let t := openModuleFrameSection M q D ⊤
  have hFrame : A.hom.app ⊤ (D.inv.app ⊤ (1 : Γ(Z, ⊤))) = E.inv.app W (1 : Γ(Y, W)) := by
    have he : D.inv ≫ A.hom = B.inv := by simp [D]
    change (D.inv ≫ A.hom).app ⊤ (1 : Γ(Z, ⊤)) = _
    rw [he]
    change E.inv.app W ((g.appIso ⊤).inv (1 : Γ(Z, ⊤))) = E.inv.app W (1 : Γ(Y, W))
    rw [map_one]
  have he : j ''ᵁ W = q ''ᵁ (⊤ : Z.Opens) := by simp [W, ← h]
  have hTransport :
      M.presheaf.map (eqToHom he).op t = openModuleFrameSection M j E W := by
    have hApp := restrictionFactorization_hom_app g j q h M (⊤ : Z.Opens)
    change A.hom.app ⊤ = _ at hApp
    rw [← hApp]
    exact hFrame
  have hRestrict := openModuleFrameSection_restrict M j E (V := W) (W := ⊤) le_top
  let r : op (j ''ᵁ W) ⟶ op q.opensRange :=
    (eqToHom (he.trans q.image_top_eq_opensRange).symm).op
  have hComp := congrArg (fun x => M.presheaf.map r x) (hTransport.trans hRestrict.symm)
  change M.presheaf.map r (M.presheaf.map (eqToHom he).op t) =
    M.presheaf.map r (M.presheaf.map (homOfLE (j.image_mono (le_top : W ≤ ⊤))).op s) at hComp
  change M.presheaf.map (homOfLE hRange).op
      (M.presheaf.map (eqToHom j.image_top_eq_opensRange.symm).op s) =
    M.presheaf.map (eqToHom q.image_top_eq_opensRange.symm).op t
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hComp ⊢
  exact hComp.symm

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section coefficient between two geometric frames is the
scalar of their change of trivialization on the chart. -/
theorem schemeLineFrameOfOpenImmersionTrivialization_changeCoefficient
    {Y : Scheme.{u}} (q : Y ⟶ X) [IsOpenImmersion q]
    (E F : M.restrict q ≅ structureModule Y) (a : Γ(X, q.opensRange))
    (ha : a • (schemeLineFrameOfOpenImmersionTrivialization M q E).sectionValue =
      (schemeLineFrameOfOpenImmersionTrivialization M q F).sectionValue) :
    (q.appIso ⊤).hom (X.presheaf.map (eqToHom q.image_top_eq_opensRange).op a) =
      (F.inv ≫ E.hom).app ⊤ (1 : Γ(Y, ⊤)) := by
  let W := q ''ᵁ (⊤ : Y.Opens)
  let j : op W ⟶ op q.opensRange := (eqToHom q.image_top_eq_opensRange.symm).op
  let k : op q.opensRange ⟶ op W := (eqToHom q.image_top_eq_opensRange).op
  let s := openModuleFrameSection M q E ⊤
  let t := openModuleFrameSection M q F ⊤
  let b : Γ(X, W) := X.presheaf.map k a
  have hBack (x : Γ(M, W)) : M.presheaf.map k (M.presheaf.map j x) = x := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      show j ≫ k = 𝟙 (op W) from Subsingleton.elim _ _, M.presheaf.map_id, ConcreteCategory.id_apply]
  change a • M.presheaf.map j s = M.presheaf.map j t at ha
  have hb := congrArg (fun x => M.presheaf.map k x) ha
  change M.val.map k (a • M.presheaf.map j s) = M.presheaf.map k (M.presheaf.map j t) at hb
  rw [M.val.map_smul] at hb
  change b • M.presheaf.map k (M.presheaf.map j s) = M.presheaf.map k (M.presheaf.map j t) at hb
  rw [hBack, hBack] at hb
  let B := (M.restrictAppIso q ⊤).hom
  have hb' : (q.appIso ⊤).hom b • E.inv.app ⊤ (1 : Γ(Y, ⊤)) = F.inv.app ⊤ (1 : Γ(Y, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso B).injective
    exact (M.smul_restrictAppIso_hom_apply q ⊤ ((q.appIso ⊤).hom b) (E.inv.app ⊤ (1 : Γ(Y, ⊤)))).trans
      ((congrArg (· • s) ((q.appIso ⊤).hom_inv_id_apply b)).trans hb)
  have hOne : E.hom.app ⊤ (E.inv.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
    congrArg (fun m : structureModule Y ⟶ structureModule Y => m.app ⊤ (1 : Γ(Y, ⊤))) E.inv_hom_id
  have hc := congrArg (E.hom.app ⊤) hb'
  rw [Scheme.Modules.Hom.app_smul, hOne] at hc
  change (q.appIso ⊤).hom b * (1 : Γ(Y, ⊤)) = _ at hc
  rw [mul_one] at hc
  exact hc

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

set_option backward.isDefEq.respectTransparency false in
/-- The transition unit transports the first frame to the second
on their common overlap. -/
theorem schemeLineFrameTransitions_unit_smul (i j : I) :
    let T : Finset I := {i, j}
    let a : Γ(X, T.inf U) := (schemeLineFrameTransitions M U E K f).unit i j |>.val
    a • moduleSectionRestriction M (chartIntersection_le U (J := T) (i := i) (by simp [T])) (E i).sectionValue =
      moduleSectionRestriction M (chartIntersection_le U (J := T) (i := j) (by simp [T])) (E j).sectionValue :=
  generatorTransition_smul _ _ ((E i).isGenerator _ (chartIntersection_le U (J := {i, j}) (i := i) (by simp)))
    ((E j).isGenerator _ (chartIntersection_le U (J := {i, j}) (i := j) (by simp)))

/-- The first cotangent Čech class of a line module with given local frames. -/
def schemeLineFrameChernClass {Index : Type} [DecidableEq Index]
    (V : Index → X.Opens) (F : ∀ i, SchemeLineFrame M (V i)) :
    ModulePresheafCechHOne (schemeCotangentPresheaf K f) V :=
  cotangentCechUnitClass (schemeSectionsOver K f) V (schemeLineFrameTransitions M V F K f)

section FrameChange

variable (F : ∀ i, SchemeLineFrame M (U i))

set_option backward.isDefEq.respectTransparency false in
private def lineFrameChangeUnit (i : I) : CechSectionUnit (A K f) U {i} := by
  let S : Finset I := {i}
  have hi : i ∈ S := by simp [S]
  change Γ(X, S.inf U)ˣ
  exact generatorTransition (A := Γ(X, S.inf U)) (frameGenerator M U E i S hi)
    (frameGenerator M U F i S hi)
    ((E i).isGenerator (S.inf U) (chartIntersection_le U hi))
    ((F i).isGenerator (S.inf U) (chartIntersection_le U hi))

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lineFrameChangeUnit_restrict_smul (i : I) {T : Finset I} (h : ({i} : Finset I) ⊆ T) :
    lineFrameCoefficient U K f (cechSectionUnitRes (A K f) U h (lineFrameChangeUnit M U E K f F i)) •
        frameGenerator M U E i T (h (by simp)) =
      frameGenerator M U F i T (h (by simp)) := by
  let S : Finset I := {i}
  let e : T.inf U ≤ S.inf U := Finset.le_inf fun _ hr => Finset.inf_le (h hr)
  let a := lineFrameCoefficient U K f (lineFrameChangeUnit M U E K f F i)
  let x := frameGenerator M U E i S (by simp [S])
  let y := frameGenerator M U F i S (by simp [S])
  have hxy : a • x = y :=
    generatorTransition_smul (A := Γ(X, S.inf U)) x y
      ((E i).isGenerator _ (chartIntersection_le U (J := S) (i := i) (by simp [S])))
      ((F i).isGenerator _ (chartIntersection_le U (J := S) (i := i) (by simp [S])))
  have hMap := congrArg (moduleSectionRestriction M e) hxy
  change M.val.map (homOfLE e).op (a • x) = moduleSectionRestriction M e y at hMap
  rw [M.val.map_smul] at hMap
  change X.presheaf.map (homOfLE e).op a • moduleSectionRestriction M e x =
    moduleSectionRestriction M e y at hMap
  have hCoeff : (X.presheaf.map (homOfLE e).op a : Γ(X, T.inf U)) =
      lineFrameCoefficient U K f (cechSectionUnitRes (A K f) U h (lineFrameChangeUnit M U E K f F i)) :=
    rfl
  rw [hCoeff] at hMap
  simpa only [x, y, frameGenerator, moduleSectionRestriction_comp] using hMap

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two families of frames on the same cover give the same first
cotangent Čech class. -/
theorem schemeLineFrameChernClass_frameChange {Index : Type} [DecidableEq Index]
    (V : Index → X.Opens) (E' F' : ∀ i, SchemeLineFrame M (V i)) :
    schemeLineFrameChernClass M K f V F' = schemeLineFrameChernClass M K f V E' := by
  apply cotangentCechUnitClass_frameChange (A K f) V _ _ (lineFrameChangeUnit M V E' K f F')
  intro i j
  let T : Finset Index := {i, j}
  let hi : i ∈ T := by simp [T]
  let hj : j ∈ T := by simp [T]
  let a := lineFrameCoefficient V K f (cechSectionUnitRes (A K f) V (T := T)
    (Finset.singleton_subset_iff.mpr hi) (lineFrameChangeUnit M V E' K f F' i))
  let b := lineFrameCoefficient V K f (cechSectionUnitRes (A K f) V (T := T)
    (Finset.singleton_subset_iff.mpr hj) (lineFrameChangeUnit M V E' K f F' j))
  let x := lineFrameCoefficient V K f (lineFrameTransition M V E' K f i j)
  let y := lineFrameCoefficient V K f (lineFrameTransition M V F' K f i j)
  apply Units.ext
  change y * a = x * b
  apply ((E' i).isGenerator (T.inf V) (chartIntersection_le V hi)).injective
  change (y * a) • frameGenerator M V E' i T hi = (x * b) • frameGenerator M V E' i T hi
  rw [mul_comm x b, mul_smul, mul_smul]
  have ha := lineFrameChangeUnit_restrict_smul M V E' K f F' i (Finset.singleton_subset_iff.mpr hi)
  have hb := lineFrameChangeUnit_restrict_smul M V E' K f F' j (Finset.singleton_subset_iff.mpr hj)
  have hx : x • frameGenerator M V E' i T hi = frameGenerator M V E' j T hj := by
    exact generatorTransition_smul _ _ ((E' i).isGenerator _ (chartIntersection_le V hi))
      ((E' j).isGenerator _ (chartIntersection_le V hj))
  have hy : y • frameGenerator M V F' i T hi = frameGenerator M V F' j T hj := by
    exact generatorTransition_smul _ _ ((F' i).isGenerator _ (chartIntersection_le V hi))
      ((F' j).isGenerator _ (chartIntersection_le V hj))
  exact (congrArg (y • ·) ha).trans (hy.trans
    ((congrArg (b • ·) hx).trans hb).symm)

end FrameChange

end

end Uniruledness.AbelianCover
