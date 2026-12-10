import Uniruledness.AbelianCover.SchemeModuleGroundLinear
import Uniruledness.AbelianCover.ModuleHOneLiftingCriterion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# First derived sections as the cokernel of an injective presentation
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

local instance globalCokernelHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

private abbrev Global (M : X.Modules) :=
  (schemeModuleGroundPresheaf K f M).obj (op ⊤)

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A global section of a sheaf module gives a map from the structure
module, linearly over the stated coefficient ring. -/
def schemeModuleGroundGlobalSectionsEquiv (M : X.Modules) :
    letI := schemeModuleGroundLinear K f
    Global K f M ≃ₗ[K] (structureModule X ⟶ M) := by
  letI := schemeModuleGroundLinear K f
  let e := globalSectionHomEquiv M
  let l : (structureModule X ⟶ M) →ₗ[K] Global K f M :=
    { toFun := e.symm
      map_add' := fun p q => by
        change (p + q).app ⊤ (1 : Γ(X, ⊤)) =
          p.app ⊤ (1 : Γ(X, ⊤)) + q.app ⊤ (1 : Γ(X, ⊤))
        rw [Scheme.Modules.Hom.add_app, AddCommGrpCat.hom_add_apply]
      map_smul' := fun r p => by
        change (schemeModuleGroundScalarHom K f r p).app ⊤ (1 : Γ(X, ⊤)) =
          schemeSectionsGroundHom K f ⊤ r • p.app ⊤ (1 : Γ(X, ⊤))
        exact schemeModuleGroundScalarHom_app K f r p ⊤ _ }
  exact (LinearEquiv.ofBijective l e.symm.bijective).symm

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a short exact sequence with injective middle, first derived
sections of the kernel identify with the quotient of right global
sections by the image of the middle global sections. -/
def moduleHOneGlobalCokernelEquiv {S : ShortComplex X.Modules} (hS : S.ShortExact) [Injective S.X₂] :
    letI := schemeModuleGroundLinear K f
    (↥(Global K f S.X₃) ⧸ ((schemeModuleGroundPresheafMap K f S.g).app (op ⊤)).hom.range) ≃ₗ[K]
      moduleHOne S.X₁ := by
  letI := schemeModuleGroundLinear K f
  let A := structureModule X
  let F₂ := schemeModuleGroundGlobalSectionsEquiv K f S.X₂
  let F₃ := schemeModuleGroundGlobalSectionsEquiv K f S.X₃
  let g := ((schemeModuleGroundPresheafMap K f S.g).app (op ⊤)).hom
  have hNat (x : Global K f S.X₂) : F₃ (g x) = F₂ x ≫ S.g := by
    apply F₃.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change S.g.app ⊤ x = (F₂ x ≫ S.g).app ⊤ (1 : Γ(X, ⊤))
    have h : (F₂ x).app ⊤ (1 : Γ(X, ⊤)) = x := F₂.symm_apply_apply x
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h]
  let δ : Global K f S.X₃ →ₗ[K] moduleHOne S.X₁ :=
    { toFun := fun x => (Ext.mk₀ (F₃ x)).comp hS.extClass rfl
      map_add' := fun x y => by rw [F₃.map_add, Ext.mk₀_add, Ext.add_comp]
      map_smul' := fun r x => by rw [RingHom.id_apply, F₃.map_smul, Ext.mk₀_smul, Ext.smul_comp] }
  have hRange : g.range ≤ δ.ker := by
    rintro _ ⟨x, rfl⟩
    change (Ext.mk₀ (F₃ (g x))).comp hS.extClass rfl = 0
    rw [hNat, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  have hKernel (x : Global K f S.X₃) (hx : δ x = 0) : x ∈ g.range := by
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ A hS (Ext.mk₀ (F₃ x)) rfl hx
    obtain ⟨p, rfl⟩ := (Ext.mk₀_bijective A S.X₂).surjective y
    have he : p ≫ S.g = F₃ x := (Ext.mk₀_bijective A S.X₃).injective
      (by simpa only [Ext.mk₀_comp_mk₀] using hy)
    refine ⟨F₂.symm p, F₃.injective ?_⟩
    rw [hNat, LinearEquiv.apply_symm_apply, he]
  have hSurj : Function.Surjective δ := by
    intro z
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ A hS z (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    obtain ⟨p, rfl⟩ := (Ext.mk₀_bijective A S.X₃).surjective x
    exact ⟨F₃.symm p, by simpa only [δ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply] using hx⟩
  let Δ := g.range.liftQ δ hRange
  refine LinearEquiv.ofBijective Δ ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero Δ).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := g.range.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero g.range).mpr (hKernel x hy)
  · intro y
    obtain ⟨x, hx⟩ := hSurj y
    exact ⟨g.range.mkQ x, hx⟩

end

end Uniruledness.AbelianCover
