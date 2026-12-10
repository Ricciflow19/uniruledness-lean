import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition

/-!
# Refinement maps on the first three Čech cochain modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} K)
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable (U : I → X.Opens) (V : J → X.Opens) (φ : J → I)
variable (h : ∀ j, V j ≤ U (φ j))

include h in
private theorem refinementOpen_le {S : Finset I} {T : Finset J} (e : S ⊆ T.image φ) :
    T.inf V ≤ S.inf U := by
  apply Finset.le_inf
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (e hi)
  exact (Finset.inf_le hj).trans (h j)

/-- Restrict a section on an old intersection to the corresponding
intersection in a refinement. -/
def modulePresheafCechRefinementRes {S : Finset I} {T : Finset J} (e : S ⊆ T.image φ) :
    ModulePresheafCechSection P U S →ₗ[K] ModulePresheafCechSection P V T :=
  (P.map (homOfLE (refinementOpen_le U V φ h e)).op).hom

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechRefinementRes_restrict
    {S T : Finset I} {S' T' : Finset J} (d : S ⊆ T) (d' : S' ⊆ T')
    (e : S ⊆ S'.image φ) (e' : T ⊆ T'.image φ) (x : ModulePresheafCechSection P U S) :
    modulePresheafCechRes P V d' (modulePresheafCechRefinementRes P U V φ h e x) =
      modulePresheafCechRefinementRes P U V φ h e' (modulePresheafCechRes P U d x) := by
  change (P.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (d' hi))).op)
      ((P.map (homOfLE (refinementOpen_le U V φ h e)).op) x) =
    (P.map (homOfLE (refinementOpen_le U V φ h e')).op)
      ((P.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (d hi))).op) x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

private abbrev evalZero (z : ModulePresheafCechZero P U) (j : J) : ModulePresheafCechSection P V {j} :=
  modulePresheafCechRefinementRes P U V φ h (by simp) (z (φ j))

private abbrev evalOne (z : ModulePresheafCechOne P U) (j k : J) : ModulePresheafCechSection P V {j, k} :=
  modulePresheafCechRefinementRes P U V φ h (by simp) (z (φ j) (φ k))

private abbrev evalTwo (z : ModulePresheafCechTwo P U) (j k l : J) : ModulePresheafCechSection P V {j, k, l} :=
  modulePresheafCechRefinementRes P U V φ h (by simp) (z (φ j) (φ k) (φ l))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refinement of a cover induces a cochain map through degree two. -/
def modulePresheafCechRefinement :
    modulePresheafCechComplex P U ⟶ modulePresheafCechComplex P V where
  τ₁ := ModuleCat.ofHom (show ModulePresheafCechZero P U →ₗ[K] ModulePresheafCechZero P V from
    { toFun := evalZero P U V φ h
      map_add' := fun x y => funext fun j => map_add
        (modulePresheafCechRefinementRes P U V φ h (S := {φ j}) (T := {j}) (by simp)) (x (φ j)) (y (φ j))
      map_smul' := fun a x => funext fun j => map_smul
        (modulePresheafCechRefinementRes P U V φ h (S := {φ j}) (T := {j}) (by simp)) a (x (φ j)) })
  τ₂ := ModuleCat.ofHom (show ModulePresheafCechOne P U →ₗ[K] ModulePresheafCechOne P V from
    { toFun := evalOne P U V φ h
      map_add' := fun x y => funext fun j => funext fun k => map_add
        (modulePresheafCechRefinementRes P U V φ h (S := {φ j, φ k}) (T := {j, k}) (by simp))
        (x (φ j) (φ k)) (y (φ j) (φ k))
      map_smul' := fun a x => funext fun j => funext fun k => map_smul
        (modulePresheafCechRefinementRes P U V φ h (S := {φ j, φ k}) (T := {j, k}) (by simp))
        a (x (φ j) (φ k)) })
  τ₃ := ModuleCat.ofHom (show ModulePresheafCechTwo P U →ₗ[K] ModulePresheafCechTwo P V from
    { toFun := evalTwo P U V φ h
      map_add' := fun x y => funext fun j => funext fun k => funext fun l => map_add
        (modulePresheafCechRefinementRes P U V φ h (S := {φ j, φ k, φ l}) (T := {j, k, l}) (by simp))
        (x (φ j) (φ k) (φ l)) (y (φ j) (φ k) (φ l))
      map_smul' := fun a x => funext fun j => funext fun k => funext fun l => map_smul
        (modulePresheafCechRefinementRes P U V φ h (S := {φ j, φ k, φ l}) (T := {j, k, l}) (by simp))
        a (x (φ j) (φ k) (φ l)) })
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext j k
    change modulePresheafCechRes P V (show ({k} : Finset J) ⊆ {j, k} by simp)
        (evalZero P U V φ h z k) -
      modulePresheafCechRes P V (show ({j} : Finset J) ⊆ {j, k} by simp)
        (evalZero P U V φ h z j) =
      evalOne P U V φ h (modulePresheafCechDifferentialZero P U z) j k
    change _ = modulePresheafCechRefinementRes P U V φ h (T := {j, k}) (by simp)
      (modulePresheafCechRes P U (show ({φ k} : Finset I) ⊆ {φ j, φ k} by simp) (z (φ k)) -
       modulePresheafCechRes P U (show ({φ j} : Finset I) ⊆ {φ j, φ k} by simp) (z (φ j)))
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (modulePresheafCechRefinementRes_restrict P U V φ h (by simp) (by simp) (by simp) (by simp) (z (φ k)))
      (modulePresheafCechRefinementRes_restrict P U V φ h (by simp) (by simp) (by simp) (by simp) (z (φ j)))
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext j k l
    let T : Finset J := {j, k, l}
    let S : Finset I := {φ j, φ k, φ l}
    change modulePresheafCechRes P V (T := T) (by simp [T]) (evalOne P U V φ h z k l) -
      modulePresheafCechRes P V (T := T) (by simp [T]) (evalOne P U V φ h z j l) +
      modulePresheafCechRes P V (T := T) (by simp [T]) (evalOne P U V φ h z j k) =
      modulePresheafCechRefinementRes P U V φ h (S := S) (T := T) (by simp [S, T])
      (modulePresheafCechRes P U (T := S) (by simp [S]) (z (φ k) (φ l)) -
       modulePresheafCechRes P U (T := S) (by simp [S]) (z (φ j) (φ l)) +
       modulePresheafCechRes P U (T := S) (by simp [S]) (z (φ j) (φ k)))
    rw [map_add, map_sub]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· - ·)
        (modulePresheafCechRefinementRes_restrict P U V φ h
          (by simp [S]) (by simp [T]) (by simp) (by simp [S, T]) (z (φ k) (φ l)))
        (modulePresheafCechRefinementRes_restrict P U V φ h
          (by simp [S]) (by simp [T]) (by simp) (by simp [S, T]) (z (φ j) (φ l))))
      (modulePresheafCechRefinementRes_restrict P U V φ h
        (by simp [S]) (by simp [T]) (by simp) (by simp [S, T]) (z (φ j) (φ k)))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refinement takes 1-cocycles to 1-cocycles. -/
def modulePresheafCechRefinementCyclesOne :
    (modulePresheafCechDifferentialOne P U).ker →ₗ[K] (modulePresheafCechDifferentialOne P V).ker := by
  let F := modulePresheafCechRefinement P U V φ h
  let d := modulePresheafCechDifferentialOne P U
  let e := modulePresheafCechDifferentialOne P V
  refine (F.τ₂.hom.domRestrict d.ker).codRestrict e.ker fun x => ?_
  have hx : d x.val = 0 := x.property
  have he : e (F.τ₂.hom x.val) = F.τ₃.hom (d x.val) := ConcreteCategory.congr_hom F.comm₂₃ x.val
  exact he.trans ((congrArg F.τ₃.hom hx).trans (map_zero _))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The refinement map descends to the first Čech group. -/
def modulePresheafCechRefinementHOne :
    ModulePresheafCechHOne P U →ₗ[K] ModulePresheafCechHOne P V := by
  let F := modulePresheafCechRefinement P U V φ h
  let d₀ := modulePresheafCechDifferentialZero P U
  let d₁ := modulePresheafCechDifferentialOne P U
  let e₀ := modulePresheafCechDifferentialZero P V
  let e₁ := modulePresheafCechDifferentialOne P V
  let bU := cechOneBoundaries d₀ d₁ (modulePresheafCech_square P U)
  let bV := cechOneBoundaries e₀ e₁ (modulePresheafCech_square P V)
  let A := modulePresheafCechRefinementCyclesOne P U V φ h
  refine bU.range.liftQ (bV.range.mkQ.comp A) ?_
  rintro _ ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  change Submodule.Quotient.mk (A (bU x)) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨F.τ₁ x, Subtype.ext ?_⟩
  exact ConcreteCategory.congr_hom F.comm₁₂ x

/-- The map on representatives is given by restricting the 1-cocycle. -/
theorem modulePresheafCechRefinementHOne_apply_mk
    (x : (modulePresheafCechDifferentialOne P U).ker) :
    modulePresheafCechRefinementHOne P U V φ h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (modulePresheafCechRefinementCyclesOne P U V φ h x) :=
  rfl

end

end Uniruledness.AbelianCover
