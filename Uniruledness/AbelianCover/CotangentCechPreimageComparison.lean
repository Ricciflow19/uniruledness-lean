import Uniruledness.AbelianCover.CotangentCechComplex

/-!
# Čech cochains on a preimage cover and its base-indexed presheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
variable (p : Y ⟶ X) (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} K) (U : MaximalChart → X.Opens)

/-- Taking preimages commutes with all finite intersections of the cover. -/
theorem schemePreimage_cechInf (J : Finset MaximalChart) :
    p ⁻¹ᵁ J.inf U = J.inf (fun i => p ⁻¹ᵁ U i) := by
  induction J using Finset.induction_on with
  | empty => rfl
  | insert i J hi ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    change (p ⁻¹ᵁ U i) ⊓ (p ⁻¹ᵁ J.inf U) = _
    rw [ih]

private abbrev onBase := (TopologicalSpace.Opens.map p.base).op ⋙ P

private abbrev preimageCover := fun i => p ⁻¹ᵁ U i

/-- The two descriptions of the sections on a Čech intersection
are canonically isomorphic by the preimage-intersection identity. -/
def cechPreimageSectionEquiv (J : Finset MaximalChart) :
    ModulePresheafCechSection (onBase p P) U J ≃ₗ[K]
      ModulePresheafCechSection P (preimageCover p U) J :=
  (P.mapIso (eqToIso (congrArg op (schemePreimage_cechInf p U J)))).toLinearEquiv

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem cechPreimageSectionEquiv_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (x : ModulePresheafCechSection (onBase p P) U J) :
    cechPreimageSectionEquiv p P U T (modulePresheafCechRes (onBase p P) U h x) =
      modulePresheafCechRes P (preimageCover p U) h (cechPreimageSectionEquiv p P U J x) := by
  let a : op (p ⁻¹ᵁ J.inf U) ⟶ op (p ⁻¹ᵁ T.inf U) :=
    (TopologicalSpace.Opens.map p.base).op.map
      (homOfLE (Finset.le_inf fun i hi => Finset.inf_le (h hi))).op
  let b : op (J.inf (preimageCover p U)) ⟶ op (T.inf (preimageCover p U)) :=
    (homOfLE (Finset.le_inf fun i hi => Finset.inf_le (h hi))).op
  let I := eqToHom (congrArg op (schemePreimage_cechInf p U J))
  let II := eqToHom (congrArg op (schemePreimage_cechInf p U T))
  change P.map II (P.map a x) = P.map b (P.map I x)
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun f => P.map f x) (Subsingleton.elim (a ≫ II) (I ≫ b))

def cechPreimageEquivZero :
    ModulePresheafCechZero (onBase p P) U ≃ₗ[K] ModulePresheafCechZero P (preimageCover p U) :=
  LinearEquiv.piCongrRight (fun i => cechPreimageSectionEquiv p P U {i})

def cechPreimageEquivOne :
    ModulePresheafCechOne (onBase p P) U ≃ₗ[K] ModulePresheafCechOne P (preimageCover p U) :=
  LinearEquiv.piCongrRight (fun i => LinearEquiv.piCongrRight (fun j => cechPreimageSectionEquiv p P U {i, j}))

def cechPreimageEquivTwo :
    ModulePresheafCechTwo (onBase p P) U ≃ₗ[K] ModulePresheafCechTwo P (preimageCover p U) :=
  LinearEquiv.piCongrRight (fun i => LinearEquiv.piCongrRight (fun j =>
    LinearEquiv.piCongrRight (fun k => cechPreimageSectionEquiv p P U {i, j, k})))

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
theorem cechPreimageEquiv_comm_zero (x : ModulePresheafCechZero (onBase p P) U) :
    cechPreimageEquivOne p P U (modulePresheafCechDifferentialZero (onBase p P) U x) =
      modulePresheafCechDifferentialZero P (preimageCover p U) (cechPreimageEquivZero p P U x) := by
  funext i j
  simp only [cechPreimageEquivOne, cechPreimageEquivZero, LinearEquiv.piCongrRight_apply,
    modulePresheafCechDifferentialZero, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sub, cechPreimageSectionEquiv_restrict]

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
theorem cechPreimageEquiv_comm_one (x : ModulePresheafCechOne (onBase p P) U) :
    cechPreimageEquivTwo p P U (modulePresheafCechDifferentialOne (onBase p P) U x) =
      modulePresheafCechDifferentialOne P (preimageCover p U) (cechPreimageEquivOne p P U x) := by
  funext i j k
  let T : Finset MaximalChart := {i, j, k}
  let hjk : ({j, k} : Finset MaximalChart) ⊆ T := by simp [T]
  let hik : ({i, k} : Finset MaximalChart) ⊆ T := by simp [T]
  let hij : ({i, j} : Finset MaximalChart) ⊆ T := by simp [T]
  change cechPreimageSectionEquiv p P U T
      (modulePresheafCechRes (onBase p P) U hjk (x j k) -
        modulePresheafCechRes (onBase p P) U hik (x i k) +
        modulePresheafCechRes (onBase p P) U hij (x i j)) =
    modulePresheafCechRes P (preimageCover p U) hjk (cechPreimageSectionEquiv p P U {j, k} (x j k)) -
      modulePresheafCechRes P (preimageCover p U) hik (cechPreimageSectionEquiv p P U {i, k} (x i k)) +
      modulePresheafCechRes P (preimageCover p U) hij (cechPreimageSectionEquiv p P U {i, j} (x i j))
  rw [map_add, map_sub, cechPreimageSectionEquiv_restrict, cechPreimageSectionEquiv_restrict,
    cechPreimageSectionEquiv_restrict]

end

end Uniruledness.AbelianCover
