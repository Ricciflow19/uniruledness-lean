import Uniruledness.AbelianCover.SchemeModuleGroundCechExact
import Uniruledness.AbelianCover.CechAcyclicMiddleConnecting
import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.ModuleShortExactSections

/-!
# The first Čech group of a scheme module from an acyclic extension
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {Index : Type} [DecidableEq Index]
variable (U : Index → X.Opens)

private abbrev P (M : X.Modules) := schemeModuleGroundPresheaf K f M

/-- The coefficient-linear maps on cochains induced by a scheme module map. -/
abbrev schemeModuleCechMap {M N : X.Modules} (p : M ⟶ N) :=
  modulePresheafCechMap (schemeModuleGroundPresheafMap K f p) U

private abbrev zeroMap {M N : X.Modules} (p : M ⟶ N) :=
  (schemeModuleCechMap K f U p).τ₁.hom

private abbrev oneMap {M N : X.Modules} (p : M ⟶ N) :=
  (schemeModuleCechMap K f U p).τ₂.hom

private abbrev twoMap {M N : X.Modules} (p : M ⟶ N) :=
  (schemeModuleCechMap K f U p).τ₃.hom

private abbrev d₀ (M : X.Modules) := modulePresheafCechDifferentialZero (P K f M) U
private abbrev d₁ (M : X.Modules) := modulePresheafCechDifferentialOne (P K f M) U

private theorem zeroMap_comm {M N : X.Modules} (p : M ⟶ N) (x : ModulePresheafCechZero (P K f M) U) :
    oneMap K f U p (d₀ K f U M x) = d₀ K f U N (zeroMap K f U p x) := by
  have h := ConcreteCategory.congr_hom (schemeModuleCechMap K f U p).comm₁₂ x
  first | exact h | exact h.symm

private theorem oneMap_comm {M N : X.Modules} (p : M ⟶ N) (x : ModulePresheafCechOne (P K f M) U) :
    twoMap K f U p (d₁ K f U M x) = d₁ K f U N (oneMap K f U p x) := by
  have h := ConcreteCategory.congr_hom (schemeModuleCechMap K f U p).comm₂₃ x
  first | exact h | exact h.symm

/-- The homomorphism on zero-cocycles induced by a scheme module map. -/
def schemeModuleCechZeroCyclesMap {M N : X.Modules} (p : M ⟶ N) :
    (d₀ K f U M).ker →ₗ[K] (d₀ K f U N).ker :=
  cechZeroCyclesMap (d₀ K f U M) (d₀ K f U N) (zeroMap K f U p) (oneMap K f U p)
    (zeroMap_comm K f U p)

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
private def schemeModuleCechHOneEquivOfAcyclicMiddleWithLift {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (hMiddle : ModuleCechOneExact U S.X₂)
    (hLift : ∀ i : Index, Function.Surjective (S.g.app (({i} : Finset Index).inf U))) :
    {E : (↥(d₀ K f U S.X₃).ker ⧸ (schemeModuleCechZeroCyclesMap K f U S.g).range) ≃ₗ[K]
      CechHOne (d₀ K f U S.X₁) (d₁ K f U S.X₁) (modulePresheafCech_square (P K f S.X₁) U) //
    ∀ (z : (d₀ K f U S.X₃).ker) (y : ModulePresheafCechZero (P K f S.X₂) U)
      (v : (d₁ K f U S.X₁).ker), zeroMap K f U S.g y = z.val →
        oneMap K f U S.f v.val = d₀ K f U S.X₂ y →
        E ((schemeModuleCechZeroCyclesMap K f U S.g).range.mkQ z) =
          (cechOneBoundaries (d₀ K f U S.X₁) (d₁ K f U S.X₁)
            (modulePresheafCech_square (P K f S.X₁) U)).range.mkQ v} := by
  have hi₁ : Function.Injective (oneMap K f U S.f) := by
    intro a b h
    funext i j
    exact (moduleShortExact_sections_kernel hS (({i, j} : Finset Index).inf U)).1
      (congrArg (fun c : ModulePresheafCechOne (P K f S.X₂) U => c i j) h)
  have hi₂ : Function.Injective (twoMap K f U S.f) := by
    intro a b h
    funext i j k
    exact (moduleShortExact_sections_kernel hS (({i, j, k} : Finset Index).inf U)).1
      (congrArg (fun c : ModulePresheafCechTwo (P K f S.X₂) U => c i j k) h)
  have hZero (W : X.Opens) (x : Γ(S.X₁, W)) : S.g.app W (S.f.app W x) = 0 := by
    change (S.f ≫ S.g).app W x = 0
    rw [S.zero]
    rfl
  have hx₀ : Function.Exact (zeroMap K f U S.f) (zeroMap K f U S.g) := by
    intro x
    constructor
    · intro hx
      have h (i : Index) :=
        (moduleShortExact_sections_kernel hS (({i} : Finset Index).inf U)).2 (x i)
          (congrArg (fun c : ModulePresheafCechZero (P K f S.X₃) U => c i) hx)
      choose y hy using h
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      funext i
      exact hZero _ (y i)
  have hx₁ : Function.Exact (oneMap K f U S.f) (oneMap K f U S.g) := by
    intro x
    constructor
    · intro hx
      have h (i j : Index) :=
        (moduleShortExact_sections_kernel hS (({i, j} : Finset Index).inf U)).2 (x i j)
          (congrArg (fun c : ModulePresheafCechOne (P K f S.X₃) U => c i j) hx)
      choose y hy using h
      exact ⟨y, funext fun i => funext fun j => hy i j⟩
    · rintro ⟨y, rfl⟩
      funext i j
      exact hZero _ (y i j)
  have hSurj : Function.Surjective (zeroMap K f U S.g) := by
    intro x
    choose y hy using fun i => hLift i (x i)
    exact ⟨y, funext hy⟩
  let E := cechHOneEquivOfAcyclicMiddle (d₀ K f U S.X₁) (d₁ K f U S.X₁) (d₀ K f U S.X₂) (d₁ K f U S.X₂)
    (d₀ K f U S.X₃) (zeroMap K f U S.f) (oneMap K f U S.f) (twoMap K f U S.f)
    (zeroMap K f U S.g) (oneMap K f U S.g) (modulePresheafCech_square (P K f S.X₁) U)
    (zeroMap_comm K f U S.f) (oneMap_comm K f U S.f) (zeroMap_comm K f U S.g) hi₁ hi₂ hx₀ hx₁ hSurj
    (schemeModuleGroundCech_exact_one K f S.X₂ U hMiddle)
  refine ⟨E, ?_⟩
  intro z y v hy hv
  exact cechHOneEquivOfAcyclicMiddle_apply_lift (d₀ K f U S.X₁) (d₁ K f U S.X₁) (d₀ K f U S.X₂) (d₁ K f U S.X₂)
    (d₀ K f U S.X₃) (zeroMap K f U S.f) (oneMap K f U S.f) (twoMap K f U S.f)
    (zeroMap K f U S.g) (oneMap K f U S.g) (modulePresheafCech_square (P K f S.X₁) U)
    (zeroMap_comm K f U S.f) (oneMap_comm K f U S.f) (zeroMap_comm K f U S.g) hi₁ hi₂ hx₀ hx₁ hSurj
    (schemeModuleGroundCech_exact_one K f S.X₂ U hMiddle) z y v hy hv

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the middle sheaf is Čech-acyclic, the first Čech group of the
kernel is the cokernel of the map on zero-cocycles of the other two
sheaves, provided the quotient sections lift on the cover. -/
def schemeModuleCechHOneEquivOfAcyclicMiddle {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (hMiddle : ModuleCechOneExact U S.X₂)
    (hLift : ∀ i : Index, Function.Surjective (S.g.app (({i} : Finset Index).inf U))) :
    (↥(d₀ K f U S.X₃).ker ⧸ (schemeModuleCechZeroCyclesMap K f U S.g).range) ≃ₗ[K]
      CechHOne (d₀ K f U S.X₁) (d₁ K f U S.X₁) (modulePresheafCech_square (P K f S.X₁) U) :=
  (schemeModuleCechHOneEquivOfAcyclicMiddleWithLift K f U hS hMiddle hLift).val

/-- A compatible zero-cochain lift computes the connecting class for
an affine cover of the kernel. -/
theorem schemeModuleCechHOneEquivOfAcyclicMiddle_apply_lift {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (hMiddle : ModuleCechOneExact U S.X₂)
    (hLift : ∀ i : Index, Function.Surjective (S.g.app (({i} : Finset Index).inf U))) :
    (z : (d₀ K f U S.X₃).ker) (y : ModulePresheafCechZero (P K f S.X₂) U)
    (v : (d₁ K f U S.X₁).ker) (hy : zeroMap K f U S.g y = z.val)
    (hv : oneMap K f U S.f v.val = d₀ K f U S.X₂ y) :
    schemeModuleCechHOneEquivOfAcyclicMiddle K f U hS hMiddle hLift
        ((schemeModuleCechZeroCyclesMap K f U S.g).range.mkQ z) =
      (cechOneBoundaries (d₀ K f U S.X₁) (d₁ K f U S.X₁)
        (modulePresheafCech_square (P K f S.X₁) U)).range.mkQ v :=
  (schemeModuleCechHOneEquivOfAcyclicMiddleWithLift K f U hS hMiddle hLift).property z y v hy hv

end

end Uniruledness.AbelianCover
