import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Abelian

/-!
# Derived sections of a sheaf of modules on a topological space
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

variable {K : Type u} [CommRing K] {T : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} K)]

private abbrev Coeff := ModuleCat.{u} K
private abbrev C := TopCat.Sheaf (ModuleCat.{u} K) T

/-- The topological sheaf of locally constant coefficients. -/
abbrev topologicalModuleUnit (K : Type u) [CommRing K] (T : TopCat.{u})
    [HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} K)] :
    TopCat.Sheaf (ModuleCat.{u} K) T :=
  (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} K)).obj (ModuleCat.of K K)

private abbrev Γtop (F : C (K := K) (T := T)) := F.obj.obj (op (⊤ : Opens T))

private abbrev constantAdj :=
  constantSheafAdj (Opens.grothendieckTopology T) (Coeff (K := K)) (isTerminalTop (α := Opens T))

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A map from the constant rank-one sheaf is a global section. -/
def topologicalModuleGlobalSectionsEquiv (F : C (K := K) (T := T)) :
    (topologicalModuleUnit K T ⟶ F) ≃ₗ[K] Γtop F := by
  let A := constantAdj (K := K) (T := T)
  let e := A.homEquiv (ModuleCat.of K K) F
  let l : (topologicalModuleUnit K T ⟶ F) →ₗ[K] Γtop F :=
    { toFun := fun f => e f 1
      map_add' := fun f g => by
        unfold e
        rw [A.homEquiv_unit, A.homEquiv_unit, A.homEquiv_unit]
        rfl
      map_smul' := fun r f => by
        unfold e
        rw [A.homEquiv_unit, A.homEquiv_unit]
        rfl }
  apply LinearEquiv.ofBijective l
  let v : (K →ₗ[K] Γtop F) ≃ₗ[K] Γtop F := LinearMap.ringLmapEquivSelf K K _
  exact v.bijective.comp ((ModuleCat.homEquiv (R := K)).bijective.comp e.bijective)

set_option backward.isDefEq.respectTransparency false in
theorem topologicalModuleGlobalSectionsEquiv_naturality {F G : C (K := K) (T := T)}
    (f : F ⟶ G) (p : topologicalModuleUnit K T ⟶ F) :
    topologicalModuleGlobalSectionsEquiv G (p ≫ f) =
      f.hom.app (op ⊤) (topologicalModuleGlobalSectionsEquiv F p) := by
  let A := constantAdj (K := K) (T := T)
  change (A.homEquiv (ModuleCat.of K K) G (p ≫ f)) 1 =
    f.hom.app (op ⊤) ((A.homEquiv (ModuleCat.of K K) F p) 1)
  rw [Adjunction.homEquiv_naturality_right]
  rfl

variable [HasExt.{u} (C (K := K) (T := T))]

/-- First derived global sections with constant coefficients. -/
abbrev topologicalModuleHOne (F : C (K := K) (T := T)) :=
  Ext (topologicalModuleUnit K T) F 1

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- An injective middle term computes first derived global sections by
the quotient of right global sections by the image of the middle. -/
def topologicalModuleHOneCokernelEquiv {S : ShortComplex (C (K := K) (T := T))}
    (hS : S.ShortExact) [Injective S.X₂] :
    (Γtop S.X₃ ⧸ (S.g.hom.app (op ⊤)).hom.range) ≃ₗ[K] topologicalModuleHOne S.X₁ := by
  let A := topologicalModuleUnit K T
  let F₂ := (topologicalModuleGlobalSectionsEquiv S.X₂).symm
  let F₃ := (topologicalModuleGlobalSectionsEquiv S.X₃).symm
  let g := (S.g.hom.app (op ⊤)).hom
  have hNat (x : Γtop S.X₂) : F₃ (g x) = F₂ x ≫ S.g := by
    apply (topologicalModuleGlobalSectionsEquiv S.X₃).injective
    rw [topologicalModuleGlobalSectionsEquiv_naturality]
    simp only [F₂, F₃, LinearEquiv.apply_symm_apply]
    rfl
  let δ : Γtop S.X₃ →ₗ[K] topologicalModuleHOne S.X₁ :=
    { toFun := fun x => (Ext.mk₀ (F₃ x)).comp hS.extClass rfl
      map_add' := fun x y => by rw [F₃.map_add, Ext.mk₀_add, Ext.add_comp]
      map_smul' := fun r x => by rw [RingHom.id_apply, F₃.map_smul, Ext.mk₀_smul, Ext.smul_comp] }
  have hRange : g.range ≤ δ.ker := by
    rintro _ ⟨x, rfl⟩
    change (Ext.mk₀ (F₃ (g x))).comp hS.extClass rfl = 0
    rw [hNat, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  have hKernel (x : Γtop S.X₃) (hx : δ x = 0) : x ∈ g.range := by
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
    exact ⟨F₃.symm p, by simpa only [δ, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply] using hx⟩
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
