import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import Uniruledness.AbelianCover.BranchData

/-!
# Coordinate splitting from the exceptional pairings

The geometric inputs are the dimensions of the two cohomology spaces,
the behavior of averaging, and the diagonal pairings with exceptional curves.
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable (F : Type*) [Field F]

/-- Sum of the coefficients indexed by the 27 sheets. -/
def characterCoordinateSum : (CoverCharacter → F) →ₗ[F] F where
  toFun u := ∑ i, u i
  map_add' u v := by simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r u := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Combinations of the 27 exceptional divisors whose coefficients sum to zero. -/
def characterAugmentation : Submodule F (CoverCharacter → F) :=
  (characterCoordinateSum F).ker

private theorem characterCoordinateSum_surjective : Function.Surjective (characterCoordinateSum F) := by
  intro r
  refine ⟨Pi.single 0 r, ?_⟩
  change (∑ i : CoverCharacter, (Pi.single 0 r : CoverCharacter → F) i) = r
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem characterAugmentation_finrank : Module.finrank F (characterAugmentation F) = 26 := by
  have h := (characterCoordinateSum F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (characterCoordinateSum_surjective F),
    finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, coverCharacter_card] at h
  change 1 + Module.finrank F (characterAugmentation F) = 27 at h
  omega

variable {F} {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Vectors paired diagonally by linear functionals, with nonzero
diagonal, form a linearly independent family. -/
theorem linearIndependent_of_diagonal_functionals {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → W) (l : I → W →ₗ[F] F) (d : I → F) (hd : ∀ i, d i ≠ 0)
    (hPair : ∀ i j, l i (a j) = if i = j then d i else 0) :
    LinearIndependent F a := by
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  have h := congrArg (l i) hu
  simp only [map_sum, map_smul, hPair, smul_eq_mul, map_zero] at h
  have hSum : (∑ j, u j * (if i = j then d i else 0)) = u i * d i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hSum] at h
  exact (mul_eq_zero.mp h).resolve_right (hd i)

/-- The sum of the exceptional classes with the prescribed augmentation coefficients. -/
noncomputable def exceptionalCombination (A : CoverCharacter → W) : characterAugmentation F →ₗ[F] W where
  toFun u := ∑ i, u.val i • A i
  map_add' u v := by
    change (∑ i, (u.val i + v.val i) • A i) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    change (∑ i, (r * u.val i) • A i) = r • ∑ i, u.val i • A i
    simp only [Finset.smul_sum, mul_smul]

private theorem exceptionalCombination_pairing (A : CoverCharacter → W)
    (pairing : CoverCharacter → W →ₗ[F] F)
    (hPairing : ∀ i j, pairing i (A j) = if j = i then -2 else 0)
    (u : characterAugmentation F) (i : CoverCharacter) :
    pairing i (exceptionalCombination A u) = (-2 : F) * u.val i := by
  change pairing i (∑ j, u.val j • A j) = _
  simp only [map_sum, map_smul, smul_eq_mul, hPairing]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

private theorem exceptionalCombination_injective [CharZero F] (A : CoverCharacter → W)
    (pairing : CoverCharacter → W →ₗ[F] F)
    (hPairing : ∀ i j, pairing i (A j) = if j = i then -2 else 0) :
    Function.Injective (exceptionalCombination (F := F) A) := by
  intro u v hu
  apply Subtype.ext
  funext i
  have h := congrArg (pairing i) hu
  rw [exceptionalCombination_pairing A pairing hPairing, exceptionalCombination_pairing A pairing hPairing] at h
  exact mul_left_cancel₀ (by norm_num : (-2 : F) ≠ 0) h

set_option backward.isDefEq.respectTransparency false in
/-- The pullback and the exceptional augmentation coordinates span once the cover has dimension 29. -/
noncomputable def coverCoordinateEquiv [CharZero F] [FiniteDimensional F V] [FiniteDimensional F W]
    (pullback : V →ₗ[F] W) (average : W →ₗ[F] V) (A : CoverCharacter → W)
    (pairing : CoverCharacter → W →ₗ[F] F) (baseExceptional : V)
    (hPullback : ∀ v, average (pullback v) = v)
    (hAverage : ∀ i, average (A i) = baseExceptional)
    (hPairing : ∀ i j, pairing i (A j) = if j = i then -2 else 0)
    (hBase : Module.finrank F V = 3) (hCover : Module.finrank F W = 29) :
    (V × characterAugmentation F) ≃ₗ[F] W := by
  let e := pullback.coprod (exceptionalCombination (F := F) A)
  have hAug (u : characterAugmentation F) : average (exceptionalCombination A u) = 0 := by
    have hu : (∑ i, u.val i) = 0 := u.property
    change average (∑ i, u.val i • A i) = 0
    simp only [map_sum, map_smul, hAverage, ← Finset.sum_smul, hu, zero_smul]
  have hZero (p : V × characterAugmentation F) (hp : e p = 0) : p = 0 := by
    change pullback p.1 + exceptionalCombination A p.2 = 0 at hp
    have h₁ := congrArg average hp
    rw [map_add, hPullback, hAug, add_zero, map_zero] at h₁
    have h₂ : p.2 = 0 := by
      apply exceptionalCombination_injective A pairing hPairing
      rw [h₁, map_zero, zero_add] at hp
      simpa only [map_zero] using hp
    exact Prod.ext h₁ h₂
  have hi : Function.Injective e := by
    intro p q h
    exact sub_eq_zero.mp (hZero (p - q) (by rw [map_sub, h, sub_self]))
  have hDim : Module.finrank F (V × characterAugmentation F) = Module.finrank F W := by
    rw [Module.finrank_prod, hBase, characterAugmentation_finrank, hCover]
  exact LinearEquiv.ofBijective e
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hi⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Constant wall pairings separate the pullback and the exceptional augmentation subspace. -/
theorem coverCoordinateMap_injective_of_constant_wall_pairings [CharZero F]
    (pullback : V →ₗ[F] W) (A : CoverCharacter → W) (pairing : CoverCharacter → W →ₗ[F] F)
    (hPullback : Function.Injective pullback)
    (hConst : ∀ v i j, pairing i (pullback v) = pairing j (pullback v))
    (hPairing : ∀ i j, pairing i (A j) = if j = i then -2 else 0) :
    Function.Injective (pullback.coprod (exceptionalCombination (F := F) A)) := by
  let e := pullback.coprod (exceptionalCombination (F := F) A)
  have hZero (p : V × characterAugmentation F) (hp : e p = 0) : p = 0 := by
    change pullback p.1 + exceptionalCombination A p.2 = 0 at hp
    have hEval (i : CoverCharacter) : pairing i (pullback p.1) + (-2 : F) * p.2.val i = 0 := by
      have h := congrArg (pairing i) hp
      rw [map_add, map_zero, exceptionalCombination_pairing A pairing hPairing] at h
      exact h
    have hCoeffs (i : CoverCharacter) : p.2.val i = p.2.val 0 := by
      apply mul_left_cancel₀ (by norm_num : (-2 : F) ≠ 0)
      have h : pairing i (pullback p.1) + (-2 : F) * p.2.val i =
          pairing i (pullback p.1) + (-2 : F) * p.2.val 0 := by
        rw [hEval i, hConst p.1 i 0, hEval 0]
      exact add_left_cancel h
    have hSum : (∑ i, p.2.val i) = 0 := p.2.property
    simp only [hCoeffs, Finset.sum_const, Finset.card_univ, coverCharacter_card, nsmul_eq_mul] at hSum
    have h₀ : p.2.val 0 = 0 := (mul_eq_zero.mp hSum).resolve_left (by norm_num)
    have hu : p.2 = 0 := Subtype.ext (funext fun i => (hCoeffs i).trans h₀)
    rw [hu, map_zero, add_zero] at hp
    have hv : p.1 = 0 := hPullback (hp.trans (map_zero pullback).symm)
    exact Prod.ext hv hu
  intro p q h
  exact sub_eq_zero.mp (hZero (p - q) (by rw [map_sub, h, sub_self]))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Constant wall pairings of pullbacks separate them from the
exceptional combinations whose coefficient sum is zero. -/
noncomputable def coverCoordinateEquiv_of_constant_wall_pairings
    [CharZero F] [FiniteDimensional F V] [FiniteDimensional F W]
    (pullback : V →ₗ[F] W) (A : CoverCharacter → W) (pairing : CoverCharacter → W →ₗ[F] F)
    (hPullback : Function.Injective pullback)
    (hConst : ∀ v i j, pairing i (pullback v) = pairing j (pullback v))
    (hPairing : ∀ i j, pairing i (A j) = if j = i then -2 else 0)
    (hBase : Module.finrank F V = 3) (hCover : Module.finrank F W = 29) :
    (V × characterAugmentation F) ≃ₗ[F] W := by
  let e := pullback.coprod (exceptionalCombination (F := F) A)
  have hi : Function.Injective e :=
    coverCoordinateMap_injective_of_constant_wall_pairings pullback A pairing hPullback hConst hPairing
  have hDim : Module.finrank F (V × characterAugmentation F) = Module.finrank F W := by
    rw [Module.finrank_prod, hBase, characterAugmentation_finrank, hCover]
  exact LinearEquiv.ofBijective e ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hi⟩

end Uniruledness.AbelianCover
