import Uniruledness.AbelianCover.SchemeModuleCechAcyclicMiddle
import Uniruledness.AppendixA.ModuleCoverSections

/-!
# Global sections are the zero-cocycles of the finite-intersection complex
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (M : X.Modules) (U : MaximalChart → X.Opens)

private abbrev P := schemeModuleGroundPresheaf K f M
private abbrev FirstOpen (i : MaximalChart) := ({i} : Finset MaximalChart).inf U
private abbrev SecondOpen (i j : MaximalChart) := ({i, j} : Finset MaximalChart).inf U

private theorem pairOfFirst_eq (i j : MaximalChart) :
    FirstOpen U i ⊓ FirstOpen U j = SecondOpen U i j := by simp

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_pair_apply (i j : MaximalChart) (h : j ∈ ({i, j} : Finset MaximalChart))
    (x : ModulePresheafCechSection (P K f M) U {j}) :
    moduleRes M (pairOfFirst_eq U i j).le
      (modulePresheafCechRes (P K f M) U (Finset.singleton_subset_iff.mpr h) x) =
        moduleRes M inf_le_right x := by
  change M.presheaf.map (homOfLE (pairOfFirst_eq U i j).le).op
    (M.presheaf.map (homOfLE (Finset.le_inf fun _ h' =>
      Finset.inf_le (Finset.singleton_subset_iff.mpr h h'))).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_pair_apply_left (i j : MaximalChart)
    (x : ModulePresheafCechSection (P K f M) U {i}) :
    moduleRes M (pairOfFirst_eq U i j).le
      (modulePresheafCechRes (P K f M) U
        (show ({i} : Finset MaximalChart) ⊆ {i, j} from by simp) x) =
        moduleRes M inf_le_left x := by
  change M.presheaf.map (homOfLE (pairOfFirst_eq U i j).le).op
    (M.presheaf.map (homOfLE (Finset.le_inf fun _ h' =>
      Finset.inf_le ((show ({i} : Finset MaximalChart) ⊆ {i, j} from by simp) h'))).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem groundCechZero_compatible (x : ModulePresheafCechZero (P K f M) U) :
    modulePresheafCechDifferentialZero (P K f M) U x = 0 ↔
      TopCat.Presheaf.IsCompatible M.presheaf (FirstOpen U) x := by
  constructor
  · intro h i j
    have h' := congrArg (fun c : ModulePresheafCechOne (P K f M) U => c i j) h
    let hi : ({i} : Finset MaximalChart) ⊆ {i, j} := by simp
    let hj : ({j} : Finset MaximalChart) ⊆ {i, j} := by simp
    change modulePresheafCechRes (P K f M) U hj (x j) -
      modulePresheafCechRes (P K f M) U hi (x i) = 0 at h'
    have e := congrArg (moduleRes M (pairOfFirst_eq U i j).le) (sub_eq_zero.mp h')
    rw [restriction_pair_apply K f M U i j (by simp), restriction_pair_apply_left K f M U] at e
    exact e.symm
  · intro h
    funext i j
    let hi : ({i} : Finset MaximalChart) ⊆ {i, j} := by simp
    let hj : ({j} : Finset MaximalChart) ⊆ {i, j} := by simp
    change modulePresheafCechRes (P K f M) U hj (x j) -
      modulePresheafCechRes (P K f M) U hi (x i) = 0
    apply sub_eq_zero.mpr
    letI : IsIso (moduleRes M (pairOfFirst_eq U i j).le) := by
      change IsIso (M.presheaf.map (homOfLE (pairOfFirst_eq U i j).le).op)
      rw [show homOfLE (pairOfFirst_eq U i j).le = eqToHom (pairOfFirst_eq U i j) from Subsingleton.elim _ _]
      infer_instance
    apply (ConcreteCategory.bijective_of_isIso (moduleRes M (pairOfFirst_eq U i j).le)).injective
    rw [restriction_pair_apply K f M U i j (by simp), restriction_pair_apply_left K f M U]
    exact (h i j).symm

/-- Restrict a global section to the single-chart terms of the complex. -/
private def groundCechGlobalRestriction :
    ((P K f M).obj (op ⊤)) →ₗ[K] ModulePresheafCechZero (P K f M) U :=
  LinearMap.pi fun i => ((P K f M).map
    (homOfLE (le_top : FirstOpen U i ≤ ⊤)).op).hom

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a covering family, the zero-cocycles are precisely the global
sections, as a module over the coefficient ring. -/
def schemeModuleCechGlobalSectionsEquiv (hU : iSup U = ⊤) :
    ((P K f M).obj (op ⊤)) ≃ₗ[K] (modulePresheafCechDifferentialZero (P K f M) U).ker := by
  let V := FirstOpen U
  have hVU : V = U := by
    funext i
    simp only [V, FirstOpen, Finset.inf_singleton]
  have hV : iSup V = ⊤ := (congrArg iSup hVU).trans hU
  let E := globalSectionsEquivCover M V hV
  let q := groundCechGlobalRestriction K f M U
  have hq (x : (P K f M).obj (op ⊤)) : q x ∈ (modulePresheafCechDifferentialZero (P K f M) U).ker :=
    (groundCechZero_compatible K f M U (q x)).mpr (restrictGlobalSection_compatible M V x)
  refine LinearEquiv.ofBijective (q.codRestrict _ hq) ⟨?_, ?_⟩
  · intro x y h
    apply E.injective
    apply Subtype.ext
    change q x = q y
    exact congrArg (fun z : (modulePresheafCechDifferentialZero (P K f M) U).ker => z.val) h
  · intro x
    let a : {y : ∀ i, Γ(M, V i) // TopCat.Presheaf.IsCompatible M.presheaf V y} :=
      ⟨x.val, (groundCechZero_compatible K f M U x.val).mp x.property⟩
    refine ⟨E.symm a, ?_⟩
    apply Subtype.ext
    change q (E.symm a) = x.val
    exact congrArg
      (fun z : {y : ∀ i, Γ(M, V i) // TopCat.Presheaf.IsCompatible M.presheaf V y} => z.val)
      (E.apply_symm_apply a)

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global-section identification commutes with morphisms of sheaf modules. -/
theorem schemeModuleCechGlobalSectionsEquiv_natural {M N : X.Modules} (p : M ⟶ N)
    (hU : iSup U = ⊤) (x : (P K f M).obj (op ⊤)) :
    schemeModuleCechGlobalSectionsEquiv K f N U hU
      ((schemeModuleGroundPresheafMap K f p).app (op ⊤) x) =
      schemeModuleCechZeroCyclesMap K f U p (schemeModuleCechGlobalSectionsEquiv K f M U hU x) := by
  apply Subtype.ext
  funext i
  exact (ConcreteCategory.congr_hom
    (p.mapPresheaf.naturality (homOfLE (le_top : FirstOpen U i ≤ ⊤)).op) x).symm

end

end Uniruledness.AbelianCover
