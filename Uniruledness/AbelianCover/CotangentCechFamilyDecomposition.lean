import Uniruledness.AbelianCover.CotangentCechMaps
import Uniruledness.AbelianCover.CechHOneChainEquiv

/-!
# Čech cohomology of a finite family of summand presheaves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}} {ι : Type*} [Fintype ι]

/-- Add the images under a finite family of linear maps on summands. -/
def linearFamilyAssembly {V : ι → Type*} {W : Type*} [∀ a, AddCommGroup (V a)]
    [∀ a, Module K (V a)] [AddCommGroup W] [Module K W] (j : ∀ a, V a →ₗ[K] W) :
    (∀ a, V a) →ₗ[K] W :=
  ∑ a, (j a).comp (LinearMap.proj a)

@[simp]
theorem linearFamilyAssembly_apply {V : ι → Type*} {W : Type*} [∀ a, AddCommGroup (V a)]
    [∀ a, Module K (V a)] [AddCommGroup W] [Module K W] (j : ∀ a, V a →ₗ[K] W) (v : ∀ a, V a) :
    linearFamilyAssembly j v = ∑ a, j a (v a) := by
  simp [linearFamilyAssembly]

private def linearPiSwap {κ : Type*} {V : ι → κ → Type*}
    [∀ a j, AddCommGroup (V a j)] [∀ a j, Module K (V a j)] :
    (∀ a j, V a j) ≃ₗ[K] (∀ j a, V a j) where
  toFun x j a := x a j
  invFun x a j := x j a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} K)
variable (Q : ι → X.Opensᵒᵖ ⥤ ModuleCat.{u} K) (j : ∀ a, Q a ⟶ P)

/-- Add the images of the summand sections in the presheaf over an individual open. -/
def modulePresheafFamilyAssembly (W : X.Opensᵒᵖ) :
    (∀ a, (Q a).obj W) →ₗ[K] (P.obj W : Type u) :=
  linearFamilyAssembly (fun a => ((j a).app W).hom)

variable {Index : Type} [DecidableEq Index]
variable (U : Index → X.Opens)

theorem modulePresheafCech_square :
    ∀ x, modulePresheafCechDifferentialOne P U (modulePresheafCechDifferentialZero P U x) = 0 := by
  intro x
  exact LinearMap.congr_fun (modulePresheafCechDifferentialOne_comp_zero P U) x

/-- First affine Čech cohomology of the given module presheaf. -/
abbrev ModulePresheafCechHOne :=
  CechHOne (modulePresheafCechDifferentialZero P U) (modulePresheafCechDifferentialOne P U)
    (modulePresheafCech_square P U)

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If summand inclusions assemble to a bijection on the opens of a
cover and their intersections, the first Čech group is the product of
the first Čech groups of the summands. -/
def modulePresheafCechFamilyHZeroOneEquiv
    (h : ∀ J : Finset Index, Function.Bijective (modulePresheafFamilyAssembly P Q j (op (J.inf U)))) :
    ((modulePresheafCechDifferentialZero P U).ker ≃ₗ[K]
      (∀ a, (modulePresheafCechDifferentialZero (Q a) U).ker)) ×
    (ModulePresheafCechHOne P U ≃ₗ[K] (∀ a, ModulePresheafCechHOne (Q a) U)) := by
  classical
  let E (J : Finset Index) :
      (∀ a, ModulePresheafCechSection (Q a) U J) ≃ₗ[K] ModulePresheafCechSection P U J :=
    LinearEquiv.ofBijective _ (h J)
  let E₀ : (∀ a, ModulePresheafCechZero (Q a) U) ≃ₗ[K] ModulePresheafCechZero P U :=
    linearPiSwap.trans (LinearEquiv.piCongrRight fun i => E {i})
  let E₁ : (∀ a, ModulePresheafCechOne (Q a) U) ≃ₗ[K] ModulePresheafCechOne P U :=
    linearPiSwap.trans (LinearEquiv.piCongrRight fun i =>
      linearPiSwap.trans (LinearEquiv.piCongrRight fun k => E {i, k}))
  let E₂ : (∀ a, ModulePresheafCechTwo (Q a) U) ≃ₗ[K] ModulePresheafCechTwo P U :=
    linearPiSwap.trans (LinearEquiv.piCongrRight fun i =>
      linearPiSwap.trans (LinearEquiv.piCongrRight fun k =>
        linearPiSwap.trans (LinearEquiv.piCongrRight fun l => E {i, k, l})))
  let M (a : ι) := modulePresheafCechMap (j a) U
  let d₀ (a : ι) := modulePresheafCechDifferentialZero (Q a) U
  let d₁ (a : ι) := modulePresheafCechDifferentialOne (Q a) U
  have h₀ (x : ∀ a, ModulePresheafCechZero (Q a) U) : E₀ x = ∑ a, (M a).τ₁ (x a) := by
    funext i
    let ev : ModulePresheafCechZero P U →ₗ[K] ModulePresheafCechSection P U {i} := LinearMap.proj i
    change modulePresheafFamilyAssembly P Q j (op (({i} : Finset Index).inf U))
      (fun a => x a i) = ev (∑ a, (M a).τ₁ (x a))
    simp only [modulePresheafFamilyAssembly, linearFamilyAssembly_apply, map_sum] <;> rfl
  have h₁ (x : ∀ a, ModulePresheafCechOne (Q a) U) : E₁ x = ∑ a, (M a).τ₂ (x a) := by
    funext i k
    let ev : ModulePresheafCechOne P U →ₗ[K] ModulePresheafCechSection P U {i, k} :=
      { toFun := fun c => c i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change modulePresheafFamilyAssembly P Q j (op (({i, k} : Finset Index).inf U))
      (fun a => x a i k) = ev (∑ a, (M a).τ₂ (x a))
    simp only [modulePresheafFamilyAssembly, linearFamilyAssembly_apply, map_sum] <;> rfl
  have h₂ (x : ∀ a, ModulePresheafCechTwo (Q a) U) : E₂ x = ∑ a, (M a).τ₃ (x a) := by
    funext i k l
    let ev : ModulePresheafCechTwo P U →ₗ[K] ModulePresheafCechSection P U {i, k, l} :=
      { toFun := fun c => c i k l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change modulePresheafFamilyAssembly P Q j (op (({i, k, l} : Finset Index).inf U))
      (fun a => x a i k l) = ev (∑ a, (M a).τ₃ (x a))
    simp only [modulePresheafFamilyAssembly, linearFamilyAssembly_apply, map_sum] <;> rfl
  let hQ (a : ι) := modulePresheafCech_square (Q a) U
  have hComm (x : ∀ a, ModulePresheafCechZero (Q a) U) :
      E₁ (cechPiMap d₀ x) = modulePresheafCechDifferentialZero P U (E₀ x) := by
    rw [h₁, h₀, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    have ha := ConcreteCategory.congr_hom (M a).comm₁₂ (x a)
    first | exact ha | exact ha.symm
  let hZero := cechKernelEquivOfChain (cechPiMap d₀) (modulePresheafCechDifferentialZero P U)
    E₀ E₁ hComm
  let comparison := cechHOneEquivOfChain (cechPiMap d₀) (cechPiMap d₁)
    (modulePresheafCechDifferentialZero P U) (modulePresheafCechDifferentialOne P U)
    (cechPiMap_comp_zero d₀ d₁ hQ) (modulePresheafCech_square P U) E₀ E₁ E₂ hComm
    (fun x => by
      rw [h₂, h₁, map_sum]
      apply Finset.sum_congr rfl
      intro a _
      have ha := ConcreteCategory.congr_hom (M a).comm₂₃ (x a)
      first | exact ha | exact ha.symm)
  exact ⟨hZero.symm.trans (cechPiCyclesEquiv d₀), comparison.symm.trans (cechPiHOneEquiv d₀ d₁ hQ)⟩

/-- The first cohomology of a finite family assembled sectionwise. -/
def modulePresheafCechFamilyHOneEquiv
    (h : ∀ J : Finset Index, Function.Bijective (modulePresheafFamilyAssembly P Q j (op (J.inf U)))) :
    ModulePresheafCechHOne P U ≃ₗ[K] (∀ a, ModulePresheafCechHOne (Q a) U) :=
  (modulePresheafCechFamilyHZeroOneEquiv P Q j U h).2

end

end Uniruledness.AbelianCover
