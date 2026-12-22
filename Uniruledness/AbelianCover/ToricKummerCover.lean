import Uniruledness.AbelianCover.BranchRatios
import Uniruledness.AbelianCover.ToricNormalization
import Uniruledness.AppendixA.ToricProperness

/-!
# The finite Kummer normalization of the toric threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory
open Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

local instance toricCover_baseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance toricCover_baseNoetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

variable [CharZero (toricScheme K).functionField]

/-- The normalization of the toric threefold in the cubic radicals of the branch ratios. -/
noncomputable def toricKummerCover (r : Fin 3 → (toricScheme K).functionField) : Scheme.{u} :=
  fieldNormalization (toricScheme K) (KummerField r)

noncomputable def toricKummerCoverMap (r : Fin 3 → (toricScheme K).functionField) :
    toricKummerCover K r ⟶ toricScheme K :=
  fieldNormalizationMap (toricScheme K) (KummerField r)

instance toricKummerCover_isIntegral (r : Fin 3 → (toricScheme K).functionField) :
    IsIntegral (toricKummerCover K r) :=
  fieldNormalization_isIntegral (toricScheme K) (KummerField r)

instance toricKummerCoverMap_isFinite (r : Fin 3 → (toricScheme K).functionField) :
    IsFinite (toricKummerCoverMap K r) :=
  toricNormalizationMap_finite K (KummerField r)

theorem toricKummerCoverMap_surjective (r : Fin 3 → (toricScheme K).functionField) :
    Function.Surjective (toricKummerCoverMap K r) :=
  fieldNormalizationMap_surjective (toricScheme K) (KummerField r)

theorem toricKummerCover_proper (r : Fin 3 → (toricScheme K).functionField) :
    IsProper (toricKummerCoverMap K r ≫ toricStructureMap K) := by
  let _ := toricStructureMap_proper K
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The function field of the cover is the extension by the prescribed radicals. -/
noncomputable def toricKummerCover_functionFieldEquiv (r : Fin 3 → (toricScheme K).functionField) :
    (toricKummerCover K r).functionField ≃+* KummerField r := by
  let f : Spec (CommRingCat.of (ChartRing K ∅)) ⟶ toricScheme K := torusInclusion K
  let _ : IsOpenImmersion f := torusInclusion_isOpenImmersion K
  let _ : IsIntegral (Spec (CommRingCat.of (ChartRing K ∅))) := faceScheme_isIntegral K ∅
  let U := f.opensRange
  let _ : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (ChartRing K ∅))) := inferInstance
    exact ⟨⟨f x, ⟨x, rfl⟩⟩⟩
  exact fieldNormalizationFunctionFieldEquiv (toricScheme K) (KummerField r) U
    (isAffineOpen_opensRange f)

/-- Four linearly equivalent branch divisors with simple coefficients give an integral proper
cover, finite and surjective over the toric base, with the degree-27 radical extension. -/
theorem toricKummerCover_of_branchDivisors
    (D : Fin 4 → AlgebraicCycle.weilDivisors (toricScheme K) ℤ)
    (hClass : ∀ i, branchWeilClass (D i) = branchWeilClass (D 3))
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) (p : Fin 3 → toricScheme K)
    (hD : ∀ i j, (D i).val (p j) = if i = j.castSucc then 1 else 0) :
    let r : Fin 3 → (toricScheme K).functionField := fun i => branchRatio D hClass i
    IsIntegral (toricKummerCover K r) ∧ IsFinite (toricKummerCoverMap K r) ∧
      Function.Surjective (toricKummerCoverMap K r) ∧
      IsProper (toricKummerCoverMap K r ≫ toricStructureMap K) ∧
      Module.finrank (toricScheme K).functionField (KummerField r) = 27 := by
  intro r
  exact ⟨toricKummerCover_isIntegral K r, toricKummerCoverMap_isFinite K r,
    toricKummerCoverMap_surjective K r, toricKummerCover_proper K r,
    finrank_kummerField_of_branchDivisors D hClass hζ p hD⟩

end Uniruledness.AbelianCover
