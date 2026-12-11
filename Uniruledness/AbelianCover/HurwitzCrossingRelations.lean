import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Logic.Equiv.Basic

/-!
# Group relations from pairwise crossings of a meridian basis
-/

namespace Uniruledness.AbelianCover

variable {ι G : Type*} [DecidableEq ι] [Group G]

/-- A Hurwitz exchange of the two indicated meridians. -/
def hurwitzExchange (g : ι → G) (i j : ι) (k : ι) : G :=
  if k = i then g j else if k = j then (g j)⁻¹ * g i * g j else g k

theorem hurwitzExchange_eq_swap_of_commute (g : ι → G) {i j : ι} (hij : i ≠ j)
    (h : Commute (g i) (g j)) : hurwitzExchange g i j = g ∘ Equiv.swap i j := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [hurwitzExchange]
  · by_cases hj : k = j
    · subst k
      change hurwitzExchange g i j j = g (Equiv.swap i j j)
      rw [hurwitzExchange, if_neg hij.symm, if_pos rfl, Equiv.swap_apply_right]
      rw [mul_assoc, h.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    · simp [hurwitzExchange, hi, hj, Equiv.swap_apply_of_ne_of_ne]

/-- Track the meridian classes under successive elementary exchanges. -/
def hurwitzLabels (pairs : ℕ → ι × ι) (g : ι → G) : ℕ → ι → G
  | 0 => g
  | n + 1 => hurwitzExchange (hurwitzLabels pairs g n) (pairs n).1 (pairs n).2

/-- Track the original label of each position under the corresponding
ordinary swaps. -/
def crossingPositions (pairs : ℕ → ι × ι) (π : Equiv.Perm ι) : ℕ → Equiv.Perm ι
  | 0 => π
  | n + 1 => (Equiv.swap (pairs n).1 (pairs n).2).trans (crossingPositions pairs π n)

private theorem hurwitzLabels_eq_composed_crossingPositions
    (pairs : ℕ → ι × ι) (π : Equiv.Perm ι) (g : ι → G) (N : ℕ)
    (hDiff : ∀ n < N, (pairs n).1 ≠ (pairs n).2)
    (hLocal : ∀ n < N, Commute (hurwitzLabels pairs (g ∘ π) n (pairs n).1)
      (hurwitzLabels pairs (g ∘ π) n (pairs n).2)) :
    ∀ n ≤ N, hurwitzLabels pairs (g ∘ π) n = g ∘ crossingPositions pairs π n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
    rw [hurwitzLabels, hurwitzExchange_eq_swap_of_commute _ (hDiff n hlt) (hLocal n hlt),
      ih (Nat.le_of_lt hlt)] <;> rfl

/-- If every pair of original meridians crosses, and the adjacent
meridians commute when they cross, the original generators commute. -/
theorem hurwitzCrossings_original_labels_commute
    (pairs : ℕ → ι × ι) (π : Equiv.Perm ι) (g : ι → G) (N : ℕ)
    (hDiff : ∀ n < N, (pairs n).1 ≠ (pairs n).2)
    (hLocal : ∀ n < N, Commute (hurwitzLabels pairs (g ∘ π) n (pairs n).1)
      (hurwitzLabels pairs (g ∘ π) n (pairs n).2))
    (hCover : ∀ i j, i ≠ j → ∃ n < N,
      (crossingPositions pairs π n (pairs n).1 = i ∧ crossingPositions pairs π n (pairs n).2 = j) ∨
      (crossingPositions pairs π n (pairs n).1 = j ∧ crossingPositions pairs π n (pairs n).2 = i)) :
    ∀ i j, Commute (g i) (g j) := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  obtain ⟨n, hn, h⟩ := hCover i j hij
  have hEq := hurwitzLabels_eq_composed_crossingPositions pairs π g N hDiff hLocal n (Nat.le_of_lt hn)
  have hG := hLocal n hn
  rw [hEq] at hG
  rcases h with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · simpa only [Function.comp_apply, hi, hj] using hG
  · exact (by simpa only [Function.comp_apply, hi, hj] using hG : Commute (g j) (g i)).symm

/-- Pairwise commuting meridians make their generated subgroup
commutative. -/
theorem meridianGenerators_isMulCommutative_closure (g : ι → G) (h : ∀ i j, Commute (g i) (g j)) :
    IsMulCommutative (Subgroup.closure (Set.range g)) :=
  Subgroup.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact h i j)

end Uniruledness.AbelianCover
