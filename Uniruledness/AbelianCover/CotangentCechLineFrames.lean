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

variable {I : Type v} [DecidableEq I] (U : I → X.Opens)
variable (E : ∀ i, SchemeLineFrame M (U i))

private theorem chartIntersection_le {J : Finset I} {i : I} (hi : i ∈ J) : J.inf U ≤ U i :=
  Finset.inf_le hi

private abbrev frameGenerator (i : I) (J : Finset I) (hi : i ∈ J) : Γ(M, J.inf U) :=
  moduleSectionRestriction M (chartIntersection_le U hi) (E i).sectionValue

variable (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K))

private abbrev A := schemeSectionsOver K f

private def lineFrameTransition (i j : I) : CechSectionUnit (A K f) U {i, j} :=
  generatorTransition (frameGenerator M U E i {i, j} (by simp))
    (frameGenerator M U E j {i, j} (by simp))
    ((E i).isGenerator _ (chartIntersection_le U (by simp)))
    ((E j).isGenerator _ (chartIntersection_le U (by simp)))

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lineFrameTransition_restrict_smul (i j : I) {T : Finset I}
    (h : ({i, j} : Finset I) ⊆ T) :
    (cechSectionUnitRes (A K f) U h (lineFrameTransition M U E K f i j) : Γ(X, T.inf U)) •
        frameGenerator M U E i T (h (by simp)) =
      frameGenerator M U E j T (h (by simp)) := by
  let S : Finset I := {i, j}
  let e : T.inf U ≤ S.inf U := Finset.le_inf fun _ hr => Finset.inf_le (h hr)
  let a := (lineFrameTransition M U E K f i j : Γ(X, S.inf U))
  let x := frameGenerator M U E i S (by simp [S])
  let y := frameGenerator M U E j S (by simp [S])
  have hxy : a • x = y := generatorTransition_smul x y _ _
  have hMap := congrArg (moduleSectionRestriction M e) hxy
  change M.val.map (homOfLE e).op (a • x) = moduleSectionRestriction M e y at hMap
  rw [M.val.map_smul] at hMap
  change (_ : Γ(X, T.inf U)) • moduleSectionRestriction M e x = moduleSectionRestriction M e y at hMap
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
    change (a : Γ(X, T.inf U)) * (b : Γ(X, T.inf U)) = d
    apply ((E i).isGenerator (T.inf U) (chartIntersection_le U (by simp [T]))).injective
    change ((a : Γ(X, T.inf U)) * b) • frameGenerator M U E i T (by simp [T]) =
      (d : Γ(X, T.inf U)) • frameGenerator M U E i T (by simp [T])
    rw [mul_comm (a : Γ(X, T.inf U)), mul_smul]
    exact (congrArg ((b : Γ(X, T.inf U)) • ·) ha).trans (hb.trans hd.symm)

/-- The first cotangent Čech class of a line module with given local frames. -/
def schemeLineFrameChernClass (V : MaximalChart → X.Opens) (F : ∀ i, SchemeLineFrame M (V i)) :
    ModulePresheafCechHOne (schemeCotangentPresheaf K f) V :=
  cotangentCechUnitClass (schemeSectionsOver K f) V (schemeLineFrameTransitions M V F K f)

end

end Uniruledness.AbelianCover
