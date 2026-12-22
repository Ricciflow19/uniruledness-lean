import Uniruledness.AbelianCover.CechHOneChainEquiv
import Uniruledness.AbelianCover.CotangentCechHOneMap
import Uniruledness.AbelianCover.TopologicalModuleCechSections

/-!
# Čech cochains under inverse image of opens
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite

universe u

noncomputable section

variable {K L L' : Type u} [CommRing K] [CompleteLattice L] [CompleteLattice L']
variable {I : Type} [DecidableEq I]
variable (m : FrameHom L L') (P : L'ᵒᵖ ⥤ ModuleCat.{u} K) (U : I → L)

private abbrev P₀ := (OrderHom.ofClass m).toFunctor.op ⋙ P

private theorem image_inf (J : Finset I) : m (J.inf U) = J.inf (m ∘ U) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => simp [Finset.inf_insert, ih]

private def imageSection (J : Finset I) :
    ModulePresheafCechSection (P₀ m P) U J ≃ₗ[K] ModulePresheafCechSection P (m ∘ U) J :=
  modulePresheafSectionCongr P (image_inf m U J)

set_option backward.isDefEq.respectTransparency false in
private theorem imageSection_restrict {J S : Finset I} (h : J ⊆ S)
    (x : ModulePresheafCechSection (P₀ m P) U J) :
    imageSection m P U S (modulePresheafCechRes (P₀ m P) U h x) =
      modulePresheafCechRes P (m ∘ U) h (imageSection m P U J x) := by
  exact modulePresheafSectionCongr_restrict P (image_inf m U J) (image_inf m U S)
    ((OrderHom.ofClass m).monotone (Finset.le_inf fun _ hi => Finset.inf_le (h hi)))
    (Finset.le_inf fun _ hi => Finset.inf_le (h hi)) x

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the opens of a cover changes its Čech section modules
by transport along preservation of finite intersections. -/
def modulePresheafCechChangeOpenLattice :
    modulePresheafCechComplex (P₀ m P) U ⟶ modulePresheafCechComplex P (m ∘ U) where
  τ₁ := ModuleCat.ofHom (show ModulePresheafCechZero (P₀ m P) U →ₗ[K] ModulePresheafCechZero P (m ∘ U) from
    { toFun := fun a i => imageSection m P U {i} (a i)
      map_add' := fun a b => funext fun i => (imageSection m P U {i}).map_add (a i) (b i)
      map_smul' := fun r a => funext fun i => (imageSection m P U {i}).map_smul r (a i) })
  τ₂ := ModuleCat.ofHom (show ModulePresheafCechOne (P₀ m P) U →ₗ[K] ModulePresheafCechOne P (m ∘ U) from
    { toFun := fun a i j => imageSection m P U {i, j} (a i j)
      map_add' := fun a b => funext fun i => funext fun j => (imageSection m P U {i, j}).map_add (a i j) (b i j)
      map_smul' := fun r a => funext fun i => funext fun j => (imageSection m P U {i, j}).map_smul r (a i j) })
  τ₃ := ModuleCat.ofHom (show ModulePresheafCechTwo (P₀ m P) U →ₗ[K] ModulePresheafCechTwo P (m ∘ U) from
    { toFun := fun a i j k => imageSection m P U {i, j, k} (a i j k)
      map_add' := fun a b => funext fun i => funext fun j => funext fun k =>
        (imageSection m P U {i, j, k}).map_add (a i j k) (b i j k)
      map_smul' := fun r a => funext fun i => funext fun j => funext fun k =>
        (imageSection m P U {i, j, k}).map_smul r (a i j k) })
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext i j
    let h₁ : ({i} : Finset I) ⊆ {i, j} := by simp
    let h₂ : ({j} : Finset I) ⊆ {i, j} := by simp
    change
      modulePresheafCechRes P (m ∘ U) h₂ (imageSection m P U {j} (a j)) -
        modulePresheafCechRes P (m ∘ U) h₁ (imageSection m P U {i} (a i)) =
        imageSection m P U {i, j} (modulePresheafCechRes (P₀ m P) U h₂ (a j) -
          modulePresheafCechRes (P₀ m P) U h₁ (a i))
    rw [map_sub, imageSection_restrict, imageSection_restrict]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext i j k
    let h₁ : ({j, k} : Finset I) ⊆ {i, j, k} := by simp
    let h₂ : ({i, k} : Finset I) ⊆ {i, j, k} := by simp
    let h₃ : ({i, j} : Finset I) ⊆ {i, j, k} := by simp
    change
      modulePresheafCechRes P (m ∘ U) h₁ (imageSection m P U {j, k} (a j k)) -
        modulePresheafCechRes P (m ∘ U) h₂ (imageSection m P U {i, k} (a i k)) +
        modulePresheafCechRes P (m ∘ U) h₃ (imageSection m P U {i, j} (a i j)) =
        imageSection m P U {i, j, k} (modulePresheafCechRes (P₀ m P) U h₁ (a j k) -
          modulePresheafCechRes (P₀ m P) U h₂ (a i k) + modulePresheafCechRes (P₀ m P) U h₃ (a i j))
    rw [map_add, map_sub, imageSection_restrict, imageSection_restrict, imageSection_restrict]

/-- The cover comparison in degree-one Čech cohomology. -/
def modulePresheafCechHOneChangeOpenLattice :
    ModulePresheafCechHOne (P₀ m P) U →ₗ[K] ModulePresheafCechHOne P (m ∘ U) :=
  modulePresheafCechHOneMap (modulePresheafCechChangeOpenLattice m P U)

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Čech cohomology of a direct image on a cover is the Čech
cohomology of the original presheaf on the inverse-image cover. -/
def modulePresheafCechHOneChangeOpenLatticeEquiv :
    ModulePresheafCechHOne (P₀ m P) U ≃ₗ[K] ModulePresheafCechHOne P (m ∘ U) := by
  let F₀ : ModulePresheafCechZero (P₀ m P) U ≃ₗ[K] ModulePresheafCechZero P (m ∘ U) :=
    LinearEquiv.piCongrRight fun i => imageSection m P U {i}
  let F₁ : ModulePresheafCechOne (P₀ m P) U ≃ₗ[K] ModulePresheafCechOne P (m ∘ U) :=
    LinearEquiv.piCongrRight fun i =>
      LinearEquiv.piCongrRight fun j => imageSection m P U {i, j}
  let F₂ : ModulePresheafCechTwo (P₀ m P) U ≃ₗ[K] ModulePresheafCechTwo P (m ∘ U) :=
    LinearEquiv.piCongrRight fun i =>
      LinearEquiv.piCongrRight fun j =>
        LinearEquiv.piCongrRight fun k => imageSection m P U {i, j, k}
  let f := modulePresheafCechChangeOpenLattice m P U
  exact cechHOneEquivOfChain _ _ _ _
    (modulePresheafCech_square (P₀ m P) U)
    (modulePresheafCech_square P (m ∘ U)) F₀ F₁ F₂
    (fun a => (ConcreteCategory.congr_hom f.comm₁₂ a).symm)
    (fun a => (ConcreteCategory.congr_hom f.comm₂₃ a).symm)

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image equivalence implements the canonical comparison. -/
theorem modulePresheafCechHOneChangeOpenLatticeEquiv_toLinearMap :
    (modulePresheafCechHOneChangeOpenLatticeEquiv m P U).toLinearMap =
      modulePresheafCechHOneChangeOpenLattice m P U := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (cechOneBoundaries _ _ (modulePresheafCech_square (P₀ m P) U)).range.mkQ_surjective x
  rfl

end

end Uniruledness.AbelianCover
