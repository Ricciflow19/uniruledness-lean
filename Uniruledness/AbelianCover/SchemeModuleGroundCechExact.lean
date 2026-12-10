import Uniruledness.AbelianCover.SchemeModuleGroundPresheaf
import Uniruledness.AbelianCover.CotangentCechComplex
import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# Translating between intrinsic and finite-intersection section cochains
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (M : X.Modules) (U : MaximalChart → X.Opens)

private abbrev P := schemeModuleGroundPresheaf K f M

private def groundSectionChangeOpen {V W : X.Opens} (h : V = W) :
    ((P K f M).obj (op V)) ≃ₗ[K] ((P K f M).obj (op W)) :=
  ((P K f M).mapIso (eqToIso (congrArg op h))).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem groundSectionChangeOpen_restrict {V V' W W' : X.Opens}
    (hV : V = V') (hW : W = W') (e : V ≤ W) (e' : V' ≤ W')
    (x : (P K f M).obj (op W)) :
    groundSectionChangeOpen K f M hV ((P K f M).map (homOfLE e).op x) =
      moduleRes M e' (groundSectionChangeOpen K f M hW x) := by
  subst V'
  subst W'
  simp [groundSectionChangeOpen, schemeModuleGroundPresheaf]
 
private theorem pairInf_eq (i j : MaximalChart) : ({i, j} : Finset MaximalChart).inf U = U i ⊓ U j := by
  simp
 
private theorem tripleInf_eq (i j k : MaximalChart) :
    ({i, j, k} : Finset MaximalChart).inf U = U i ⊓ U j ⊓ U k := by
  simp [inf_assoc]

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic Čech gluing criterion for a sheaf of modules implies
degree-one exactness of its ground-linear finite-intersection complex. -/
theorem schemeModuleGroundCech_exact_one (h : ModuleCechOneExact U M) :
    Function.Exact (modulePresheafCechDifferentialZero (P K f M) U)
      (modulePresheafCechDifferentialOne (P K f M) U) := by
  intro x
  constructor
  · intro hx
    let b (i j : MaximalChart) : Γ(M, U i ⊓ U j) :=
      groundSectionChangeOpen K f M (pairInf_eq U i j) (x i j)
    have her {J T : Finset MaximalChart} (hJT : J ⊆ T) {V W : X.Opens}
        (eV : T.inf U = V) (eW : J.inf U = W) (e : V ≤ W)
        (y : ModulePresheafCechSection (P K f M) U J) :
        groundSectionChangeOpen K f M eV (modulePresheafCechRes (P K f M) U hJT y) =
          moduleRes M e (groundSectionChangeOpen K f M eW y) :=
      groundSectionChangeOpen_restrict K f M eV eW
        (Finset.le_inf fun _ hi => Finset.inf_le (hJT hi)) e y
    have hb (i j k : MaximalChart) :
        moduleRes M (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right) (b i k) =
          moduleRes M inf_le_left (b i j) +
            moduleRes M (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
              le_inf (inf_le_left.trans inf_le_right) inf_le_right) (b j k) := by
      let T : Finset MaximalChart := {i, j, k}
      let p : ({i, k} : Finset MaximalChart) ⊆ T := by simp [T]
      let q : ({i, j} : Finset MaximalChart) ⊆ T := by simp [T]
      let r : ({j, k} : Finset MaximalChart) ⊆ T := by simp [T]
      let v := modulePresheafCechRes (P K f M) U p (x i k)
      let w := modulePresheafCechRes (P K f M) U q (x i j)
      let t := modulePresheafCechRes (P K f M) U r (x j k)
      have hZero : t - v + w = 0 := congrFun (congrFun (congrFun hx i) j) k
      have hSum : v = w + t := by
        apply sub_eq_zero.mp
        calc
          v - (w + t) = -(t - v + w) := by abel
          _ = 0 := by rw [hZero, neg_zero]
      have H := congrArg (groundSectionChangeOpen K f M (tripleInf_eq U i j k)) hSum
      rw [map_add, her p (tripleInf_eq U i j k) (pairInf_eq U i k)
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
        her q (tripleInf_eq U i j k) (pairInf_eq U i j) inf_le_left,
        her r (tripleInf_eq U i j k) (pairInf_eq U j k)
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right)] at H
      exact H
    obtain ⟨a, ha⟩ := h b hb
    let e (i : MaximalChart) : ({i} : Finset MaximalChart).inf U = U i := by simp
    let a' : ModulePresheafCechZero (P K f M) U :=
      fun i => (groundSectionChangeOpen K f M (e i)).symm (a i)
    refine ⟨a', ?_⟩
    funext i j
    let p : ({i} : Finset MaximalChart) ⊆ {i, j} := by simp
    let q : ({j} : Finset MaximalChart) ⊆ {i, j} := by simp
    change modulePresheafCechRes (P K f M) U q (a' j) -
      modulePresheafCechRes (P K f M) U p (a' i) = x i j
    apply (groundSectionChangeOpen K f M (pairInf_eq U i j)).injective
    rw [map_sub, her q (pairInf_eq U i j) (e j) inf_le_right,
      her p (pairInf_eq U i j) (e i) inf_le_left]
    change moduleRes M inf_le_right (groundSectionChangeOpen K f M (e j) (a' j)) -
      moduleRes M inf_le_left (groundSectionChangeOpen K f M (e i) (a' i)) = b i j
    simp only [a', LinearEquiv.apply_symm_apply]
    exact (ha i j).symm
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (modulePresheafCechDifferentialOne_comp_zero (P K f M) U) y

end

end Uniruledness.AbelianCover
