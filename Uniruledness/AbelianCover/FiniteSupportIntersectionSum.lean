import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Comparing finite intersection sums indexed by support and local primes
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

universe u v

variable {A : Type u} {B : Type v} (j : A → B) (hj : Function.Injective j)
    (T : Finset A) (m : B → ℤ) [Fintype {y : B // m y ≠ 0}]

include hj in

/-- A sum over the actual support agrees with a local-prime sum when
corresponding nonzero terms agree, and omitted terms are zero. -/
theorem finiteSupport_sum_eq_local_sum
    (L : {y : B // m y ≠ 0} → ℤ) (R : A → ℤ)
    (hEq : ∀ a ∈ T, ∀ h : m (j a) ≠ 0, R a = L ⟨j a,h⟩)
    (hZero : ∀ a ∈ T, m (j a) = 0 → R a = 0)
    (hOutside : ∀ y : {y : B // m y ≠ 0}, y.val ∉ j '' (T : Set A) → L y = 0) :
    ∑ y : {y : B // m y ≠ 0}, L y = ∑ a ∈ T, R a := by
  classical
  let S := T.filter (fun a => m (j a) ≠ 0)
  let U := (Finset.univ : Finset {y : B // m y ≠ 0}).filter
    (fun y => y.val ∈ j '' (T : Set A))
  have hL : (∑ y ∈ U, L y) = ∑ y : {y : B // m y ≠ 0}, L y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y _ hy
    exact hOutside y (fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hR : (∑ a ∈ S, R a) = ∑ a ∈ T, R a := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    apply hZero a ha
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨ha,h⟩)
  rw [← hL,← hR]
  symm
  refine Finset.sum_bij (fun a ha => ⟨j a,(Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,(Finset.mem_filter.mp ha).1,rfl⟩⟩
  · intro a ha b hb he
    exact hj (congrArg Subtype.val he)
  · intro y hy
    obtain ⟨a,ha,he⟩ := (Finset.mem_filter.mp hy).2
    have h : m (j a) ≠ 0 := he ▸ y.property
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,Subtype.ext he⟩
  · intro a ha
    exact hEq a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2

end

end Uniruledness.AbelianCover
