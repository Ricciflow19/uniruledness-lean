import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AppendixA.ModuleCoverSections

/-!
# Gluing compatible local morphisms of scheme modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u v

noncomputable section

variable {X : Scheme.{u}} (M N : X.Modules)

/-- A morphism on all sections over subopens of one specified open. -/
structure SchemeModuleLocalMap (U : X.Opens) where
  app (V : X.Opens) (hV : V ≤ U) : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V)
  naturality {V W : X.Opens} (hV : V ≤ U) (h : W ≤ V) (x : Γ(M, V)) :
    moduleSectionRestriction N h (app V hV x) = app W (h.trans hV) (moduleSectionRestriction M h x)

variable {ι : Type v} (C : ι → X.Opens) (hC : iSup C = ⊤)
include hC

private theorem infCover (U : X.Opens) : U ≤ ⨆ i, U ⊓ C i := by
  intro x hx
  have h : x ∈ iSup C := by rw [hC]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  exact Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 15700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local linear maps that agree on overlaps give a morphism of the
actual sheaf modules. -/
def schemeModuleHomOfCompatibleLocalMaps (F : ∀ i, SchemeModuleLocalMap M N (C i))
    (hF : ∀ i j W (hi : W ≤ C i) (hj : W ≤ C j) (x : Γ(M, W)),
      (F i).app W hi x = (F j).app W hj x) :
    { φ : M ⟶ N // ∀ U (x : Γ(M, U)) i,
        moduleSectionRestriction N (inf_le_left : U ⊓ C i ≤ U) (φ.app U x) =
          (F i).app (U ⊓ C i) inf_le_right (moduleSectionRestriction M inf_le_left x) } := by
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  let a (U : X.Opens) (x : Γ(M, U)) (i : ι) : Γ(N, U ⊓ C i) :=
    (F i).app (U ⊓ C i) inf_le_right (moduleSectionRestriction M inf_le_left x)
  have hCompat (U : X.Opens) (x : Γ(M, U)) :
      TopCat.Presheaf.IsCompatible N.presheaf (fun i => U ⊓ C i) (a U x) := by
    intro i j
    let I := U ⊓ C i
    let J := U ⊓ C j
    let W := I ⊓ J
    let hi : W ≤ C i := inf_le_left.trans inf_le_right
    let hj : W ≤ C j := inf_le_right.trans inf_le_right
    change moduleSectionRestriction N (show W ≤ I from inf_le_left) (a U x i) =
      moduleSectionRestriction N (show W ≤ J from inf_le_right) (a U x j)
    unfold a
    rw [(F i).naturality, (F j).naturality, moduleSectionRestriction_comp, moduleSectionRestriction_comp]
    exact hF i j W hi hj _
  have hGlued (U : X.Opens) (x : Γ(M, U)) :
      ∃ y : Γ(N, U), ∀ i, moduleSectionRestriction N (inf_le_left : U ⊓ C i ≤ U) y = a U x i := by
    let ρ (i : ι) : U ⊓ C i ⟶ U := homOfLE inf_le_left
    obtain ⟨y, hy, _⟩ := S.existsUnique_gluing' (fun i => U ⊓ C i) U ρ (infCover C hC U)
      (a U x) (hCompat U x)
    exact ⟨y, hy⟩
  choose g hg using hGlued
  let lin (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := g U
      map_add' x y := by
        apply S.eq_of_locally_eq' (fun i => U ⊓ C i) U (fun _ => homOfLE inf_le_left) (infCover C hC U)
        intro i
        change moduleSectionRestriction N (inf_le_left : U ⊓ C i ≤ U) (g U (x + y)) =
          moduleSectionRestriction N inf_le_left (g U x + g U y)
        rw [hg, show moduleSectionRestriction N (inf_le_left : U ⊓ C i ≤ U) (g U x + g U y) =
          moduleSectionRestriction N inf_le_left (g U x) + moduleSectionRestriction N inf_le_left (g U y) from
          map_add (N.presheaf.map (homOfLE (inf_le_left : U ⊓ C i ≤ U)).op) _ _, hg, hg]
        simp only [a, moduleSectionRestriction, map_add]
      map_smul' r x := by
        apply S.eq_of_locally_eq' (fun i => U ⊓ C i) U (fun _ => homOfLE inf_le_left) (infCover C hC U)
        intro i
        let j := (homOfLE (inf_le_left : U ⊓ C i ≤ U)).op
        change moduleSectionRestriction N (inf_le_left : U ⊓ C i ≤ U) (g U (r • x)) =
          moduleSectionRestriction N inf_le_left (r • g U x)
        rw [hg, show moduleSectionRestriction N (inf_le_left : U ⊓ C i ≤ U) (r • g U x) =
          X.presheaf.map j r • moduleSectionRestriction N inf_le_left (g U x) from N.val.map_smul j r _, hg]
        change (F i).app (U ⊓ C i) inf_le_right (M.val.map j (r • x)) =
          X.presheaf.map j r • (F i).app (U ⊓ C i) inf_le_right (M.val.map j x)
        rw [M.val.map_smul, map_smul] }
  refine ⟨⟨{ app := fun U => ModuleCat.ofHom (lin U.unop), naturality := ?_ }⟩, ?_⟩
  all_goals try exact hg
  intro U V j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let h : V.unop ≤ U.unop := j.unop.le
  change g V.unop (moduleSectionRestriction M h x) = moduleSectionRestriction N h (g U.unop x)
  apply S.eq_of_locally_eq' (fun i => V.unop ⊓ C i) V.unop (fun _ => homOfLE inf_le_left) (infCover C hC V.unop)
  intro i
  let W := V.unop ⊓ C i
  let H := U.unop ⊓ C i
  let hW : W ≤ H := inf_le_inf_right _ h
  change moduleSectionRestriction N (inf_le_left : W ≤ V.unop) (g V.unop (moduleSectionRestriction M h x)) =
    moduleSectionRestriction N inf_le_left (moduleSectionRestriction N h (g U.unop x))
  rw [hg]
  change (F i).app W inf_le_right (moduleSectionRestriction M inf_le_left (moduleSectionRestriction M h x)) = _
  calc
    _ = (F i).app W inf_le_right (moduleSectionRestriction M hW (moduleSectionRestriction M inf_le_left x)) := by
      rw [moduleSectionRestriction_comp, moduleSectionRestriction_comp]
    _ = moduleSectionRestriction N hW ((F i).app H inf_le_right (moduleSectionRestriction M inf_le_left x)) :=
      ((F i).naturality inf_le_right hW _).symm
    _ = moduleSectionRestriction N hW (moduleSectionRestriction N inf_le_left (g U.unop x)) :=
      congrArg (moduleSectionRestriction N hW) (hg U.unop x i).symm
    _ = _ := by rw [moduleSectionRestriction_comp, moduleSectionRestriction_comp]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible mutually inverse local maps yield an isomorphism of
the actual scheme modules. -/
def schemeModuleIsoOfCompatibleLocalMaps
    (F : ∀ i, SchemeModuleLocalMap M N (C i)) (G : ∀ i, SchemeModuleLocalMap N M (C i))
    (hF : ∀ i j W (hi : W ≤ C i) (hj : W ≤ C j) (x : Γ(M, W)), (F i).app W hi x = (F j).app W hj x)
    (hG : ∀ i j W (hi : W ≤ C i) (hj : W ≤ C j) (x : Γ(N, W)), (G i).app W hi x = (G j).app W hj x)
    (hGF : ∀ i W h, Function.LeftInverse ((G i).app W h) ((F i).app W h))
    (hFG : ∀ i W h, Function.LeftInverse ((F i).app W h) ((G i).app W h)) : M ≅ N := by
  let f := schemeModuleHomOfCompatibleLocalMaps M N C hC F hF
  let g := schemeModuleHomOfCompatibleLocalMaps N M C hC G hG
  refine { hom := f.val, inv := g.val, hom_inv_id := ?_, inv_hom_id := ?_ }
  · let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.val.app U.unop (f.val.app U.unop x) = x
    apply S.eq_of_locally_eq' (fun i => U.unop ⊓ C i) U.unop (fun _ => homOfLE inf_le_left)
      (infCover C hC U.unop)
    intro i
    change moduleSectionRestriction M (inf_le_left : U.unop ⊓ C i ≤ U.unop)
      (g.val.app U.unop (f.val.app U.unop x)) = moduleSectionRestriction M inf_le_left x
    rw [g.property, f.property]
    exact hGF i _ _ _
  · let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.val.app U.unop (g.val.app U.unop x) = x
    apply S.eq_of_locally_eq' (fun i => U.unop ⊓ C i) U.unop (fun _ => homOfLE inf_le_left)
      (infCover C hC U.unop)
    intro i
    change moduleSectionRestriction N (inf_le_left : U.unop ⊓ C i ≤ U.unop)
      (f.val.app U.unop (g.val.app U.unop x)) = moduleSectionRestriction N inf_le_left x
    rw [f.property, g.property]
    exact hFG i _ _ _

end

end Uniruledness.AbelianCover
