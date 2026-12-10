import Uniruledness.AbelianCover.SchemeModuleSectionPullback

/-!
# Pullback of sections through an open restriction square
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X Y : Scheme.{u}}

/-- Interpret a module section on an equal open. -/
def schemeModuleSectionChangeOpen {M : X.Modules} {U V : X.Opens} (h : U = V) (s : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (eqToHom (congrArg op h)) s

theorem schemeModuleSectionChangeOpen_trans {M : X.Modules} {U V W : X.Opens}
    (h₁ : U = V) (h₂ : V = W) (s : Γ(M, U)) :
    schemeModuleSectionChangeOpen h₂ (schemeModuleSectionChangeOpen h₁ s) =
      schemeModuleSectionChangeOpen (h₁.trans h₂) s := by
  cases h₁
  cases h₂
  simp [schemeModuleSectionChangeOpen]

theorem schemeModuleSectionChangeOpen_one {U V : X.Opens} (h : U = V) :
    schemeModuleSectionChangeOpen (M := structureModule X) h (1 : Γ(X, U)) = (1 : Γ(X, V)) := by
  cases h
  simp [schemeModuleSectionChangeOpen] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleSectionChangeOpen_natural {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (h : U = V) (s : Γ(M, U)) :
    schemeModuleSectionChangeOpen h (φ.app U s) = φ.app V (schemeModuleSectionChangeOpen h s) := by
  cases h
  simp [schemeModuleSectionChangeOpen]

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleSectionPullback_congr {p q : Y ⟶ X} (h : p = q) (M : X.Modules)
    {U : X.Opens} (s : Γ(M, U)) :
    schemeModuleSectionChangeOpen (congrArg (fun a : Y ⟶ X => a ⁻¹ᵁ U) h)
      (((Scheme.Modules.pullbackCongr h).hom.app M).app (p ⁻¹ᵁ U) (schemeModuleSectionPullback p M s)) =
      schemeModuleSectionPullback q M s := by
  cases h
  simp [schemeModuleSectionChangeOpen, Scheme.Modules.pullbackCongr]

theorem schemeModuleSectionPullback_changeOpen (p : Y ⟶ X) (M : X.Modules)
    {U V : X.Opens} (h : U = V) (s : Γ(M, U)) :
    schemeModuleSectionChangeOpen (congrArg (fun W : X.Opens => p ⁻¹ᵁ W) h) (schemeModuleSectionPullback p M s) =
      schemeModuleSectionPullback p M (schemeModuleSectionChangeOpen h s) := by
  cases h
  simp [schemeModuleSectionChangeOpen]

variable {X' Y' : Scheme.{u}} (p : Y ⟶ X) (q : Y' ⟶ X')
variable (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j] (h : j ≫ p = q ≫ i)
variable (M : X.Modules)

/-- The comparison of pullback and restriction in a commutative square
whose horizontal maps are open immersions. -/
def schemeModulePullbackRestrictSquareIso :
    ((Scheme.Modules.pullback p).obj M).restrict j ≅ (Scheme.Modules.pullback q).obj (M.restrict i) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app ((Scheme.Modules.pullback p).obj M) ≪≫
    (Scheme.Modules.pullbackComp j p).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp q i).symm.app M ≪≫
    (Scheme.Modules.pullback q).mapIso ((Scheme.Modules.restrictFunctorIsoPullback i).symm.app M)

set_option maxHeartbeats 9400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a section and restriction to an open agree with first
restricting to the corresponding open and pulling back there. -/
theorem schemeModuleSectionPullback_restrictSquare {U : X.Opens} (s : Γ(M, U)) :
    schemeModuleSectionChangeOpen (congrArg (fun a : Y' ⟶ X => a ⁻¹ᵁ U) h)
      ((schemeModulePullbackRestrictSquareIso p q i j h M).hom.app ((j ≫ p) ⁻¹ᵁ U)
        (moduleRes ((Scheme.Modules.pullback p).obj M) (j.image_preimage_le (p ⁻¹ᵁ U))
          (schemeModuleSectionPullback p M s))) =
      schemeModuleSectionPullback q (M.restrict i) (moduleRes M (i.image_preimage_le U) s) := by
  let T := (j ≫ p) ⁻¹ᵁ U
  let T' := (q ≫ i) ⁻¹ᵁ U
  let hT : T = T' := congrArg (fun a : Y' ⟶ X => a ⁻¹ᵁ U) h
  let A := (Scheme.Modules.restrictFunctorIsoPullback j).app ((Scheme.Modules.pullback p).obj M)
  let B := (Scheme.Modules.pullbackComp j p).app M
  let C := (Scheme.Modules.pullbackCongr h).app M
  let D := (Scheme.Modules.pullbackComp q i).symm.app M
  let I := (Scheme.Modules.restrictFunctorIsoPullback i).app M
  let E := (Scheme.Modules.pullback q).mapIso I.symm
  let u := moduleRes ((Scheme.Modules.pullback p).obj M) (j.image_preimage_le (p ⁻¹ᵁ U))
    (schemeModuleSectionPullback p M s)
  let v := schemeModuleSectionPullback (j ≫ p) M s
  let w := schemeModuleSectionPullback (q ≫ i) M s
  have hAB : B.hom.app T (A.hom.app T u) = v := by
    rw [show A.hom.app T u = schemeModuleSectionPullback j ((Scheme.Modules.pullback p).obj M)
        (schemeModuleSectionPullback p M s) from
      schemeModuleSectionPullback_openImmersion j _ (schemeModuleSectionPullback p M s),
      ← schemeModuleSectionPullback_comp p M j s]
    exact congrArg (fun φ => φ.app T v) B.inv_hom_id
  have hC : schemeModuleSectionChangeOpen hT (C.hom.app T v) = w :=
    schemeModuleSectionPullback_congr h M s
  have hI : I.inv.app (i ⁻¹ᵁ U) (schemeModuleSectionPullback i M s) =
      moduleRes M (i.image_preimage_le U) s := by
    rw [← schemeModuleSectionPullback_openImmersion i M s]
    exact congrArg (fun φ => φ.app (i ⁻¹ᵁ U) (moduleRes M (i.image_preimage_le U) s)) I.hom_inv_id
  have hDE : E.hom.app T' (D.hom.app T' w) =
      schemeModuleSectionPullback q (M.restrict i) (moduleRes M (i.image_preimage_le U) s) := by
    rw [show D.hom.app T' w = schemeModuleSectionPullback q ((Scheme.Modules.pullback i).obj M)
        (schemeModuleSectionPullback i M s) from schemeModuleSectionPullback_comp i M q s]
    have hn := (schemeModuleSectionPullback_natural q ((Scheme.Modules.pullback i).obj M) I.inv
      (schemeModuleSectionPullback i M s)).symm
    rw [hI] at hn
    exact hn
  change schemeModuleSectionChangeOpen hT ((A ≪≫ B ≪≫ C ≪≫ D ≪≫ E).hom.app T u) = _
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  calc
    _ = schemeModuleSectionChangeOpen hT (E.hom.app T (D.hom.app T (C.hom.app T v))) :=
      congrArg (fun x => schemeModuleSectionChangeOpen hT (E.hom.app T (D.hom.app T (C.hom.app T x)))) hAB
    _ = E.hom.app T' (D.hom.app T' (schemeModuleSectionChangeOpen hT (C.hom.app T v))) :=
      (schemeModuleSectionChangeOpen_natural E.hom hT (D.hom.app T (C.hom.app T v))).trans
        (congrArg (E.hom.app T') (schemeModuleSectionChangeOpen_natural D.hom hT (C.hom.app T v)))
    _ = E.hom.app T' (D.hom.app T' w) :=
      congrArg (fun x => E.hom.app T' (D.hom.app T' x)) hC
    _ = _ := hDE

end

end Uniruledness.AbelianCover
