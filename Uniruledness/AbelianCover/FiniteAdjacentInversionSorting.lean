import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Basic.Real.Basic

/-! Adjacent inversion swaps suffice to order a fixed finite
set by a label. This only uses the relative order of values. -/

namespace Uniruledness.AbelianCover

open Finset Function

noncomputable section

variable {C A : Type} [Fintype C]

omit [Fintype C] in
/-- Lowering the upper value of an adjacent pair just below
the lower value exchanges only the order of the pair. -/
theorem order_iff_of_lowering_adjacent_value {f g : C → ℝ} (hf : Injective f)
    {p q : C} (hpq : f p < f q)
    (hAdj : ∀ x, ¬ (f p < f x ∧ f x < f q))
    (hFixed : ∀ x, x ≠ q → g x = f x) (hNew : g q < f p)
    (hBefore : ∀ x, f x < f p → f x < g q) (x y : C) :
    g x < g y ↔ (x = q ∧ y = p) ∨ ((x, y) ≠ (p, q) ∧ f x < f y) := by
  have hpNe : p ≠ q := fun h => hpq.ne (congrArg f h)
  by_cases hx : x = q
  · subst x
    by_cases hy : y = q
    · subst y
      simp [hpNe.symm]
    rw [hFixed y hy]
    by_cases hyp : y = p
    · subst y
      simp [hNew]
    have hEq : f y ≠ f p := fun h => hyp (hf h)
    constructor
    · intro h
      have hLess : f p < f y := lt_of_le_of_ne
        (le_of_not_gt (fun h' => h.not_gt (hBefore _ h'))) hEq.symm
      have hLarge : f q < f y := lt_of_le_of_ne
        (le_of_not_gt (fun h' => hAdj y ⟨hLess, h'⟩)) (fun he => hy (hf he.symm))
      exact Or.inr ⟨fun he => hpNe.symm (congrArg Prod.fst he), hLarge⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact (hyp h).elim
      · exact hNew.trans (hpq.trans h)
  · by_cases hy : y = q
    · subst y
      rw [hFixed x hx]
      constructor
      · intro h
        have hLess := h.trans hNew
        exact Or.inr ⟨fun he => hLess.ne (congrArg f (congrArg Prod.fst he)), hLess.trans hpq⟩
      · rintro (⟨h, _⟩ | ⟨hne, h⟩)
        · exact (hx h).elim
        · have hpNe' : x ≠ p := fun he => hne (Prod.ext he rfl)
          have hb : f x < f p := lt_of_le_of_ne (le_of_not_gt (fun hh => hAdj x ⟨hh, h⟩))
            (fun hEq => hpNe' (hf hEq))
          exact hBefore _ hb
    · rw [hFixed x hx, hFixed y hy]
      simp [hx, Prod.mk.injEq, hy]

private def inversionPairs (indices : C → ℕ) (height : C → ℝ) : Finset (C × C) :=
  open Classical in univ.filter (fun z => height z.1 < height z.2 ∧ indices z.2 < indices z.1)

private def elementsBetween (height : C → ℝ) (p q : C) : Finset C :=
  open Classical in univ.filter (fun x => height p < height x ∧ height x < height q)

private theorem exists_adjacent_inversion (indices : C → ℕ) (height : C → ℝ)
    (h : ∃ p q, height p < height q ∧ indices q < indices p) :
    ∃ p q, height p < height q ∧ indices q < indices p ∧
      ∀ x, ¬ (height p < height x ∧ height x < height q) := by
  classical
  let P (n : ℕ) := ∃ p q, height p < height q ∧ indices q < indices p ∧
    (elementsBetween height p q).card = n
  have hP : ∃ n, P n := by
    obtain ⟨p, q, hpq, hIndex⟩ := h
    exact ⟨_, p, q, hpq, hIndex, rfl⟩
  obtain ⟨p, q, hpq, hIndex, hCard⟩ := Nat.find_spec hP
  refine ⟨p, q, hpq, hIndex, fun x hx => ?_⟩
  have hxBetween : x ∈ elementsBetween height p q := mem_filter.mpr ⟨mem_univ _, hx⟩
  by_cases hIx : indices x < indices p
  · have hSS : elementsBetween height p x ⊂ elementsBetween height p q := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨fun z hz => ?_, fun he => ?_⟩
      · have hz' := (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_univ _, hz'.1, hz'.2.trans hx.2⟩
      · have he' : x ∈ elementsBetween height p x := he.symm ▸ hxBetween
        exact (lt_irrefl (height x)) (mem_filter.mp he').2.2
    have hSmall := card_lt_card hSS
    rw [hCard] at hSmall
    exact (Nat.find_min hP hSmall) ⟨p, x, hx.1, hIx, rfl⟩
  · have hSS : elementsBetween height x q ⊂ elementsBetween height p q := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨fun z hz => ?_, fun he => ?_⟩
      · have hz' := (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_univ _, hx.1.trans hz'.1, hz'.2⟩
      · have he' : x ∈ elementsBetween height x q := he.symm ▸ hxBetween
        exact (lt_irrefl (height x)) (mem_filter.mp he').2.1
    have hSmall := card_lt_card hSS
    rw [hCard] at hSmall
    exact (Nat.find_min hP hSmall) ⟨x, q, hx.2, hIndex.trans_le (le_of_not_gt hIx), rfl⟩

set_option maxHeartbeats 3500000 in
/-- If every adjacent inversion of the labels can be
swapped within the family of heights, the family contains a
height ordering that is nondecreasing in the labels. -/
theorem exists_nondecreasing_label_order_of_adjacent_swaps
    (indices : C → ℕ) (height : A → C → ℝ) (a₀ : A)
    (hSwap : ∀ a p q, height a p < height a q → indices q < indices p →
      (∀ x, ¬ (height a p < height a x ∧ height a x < height a q)) →
      ∃ a', ∀ x y, height a' x < height a' y ↔
        (x = q ∧ y = p) ∨ ((x, y) ≠ (p, q) ∧ height a x < height a y)) :
    ∃ a, ∀ p q, height a p < height a q → indices p ≤ indices q := by
  classical
  let P (n : ℕ) := ∃ a, (inversionPairs indices (height a)).card = n
  have hP : ∃ n, P n := ⟨_, a₀, rfl⟩
  obtain ⟨a, hCard⟩ := Nat.find_spec hP
  refine ⟨a, fun p q hpq => le_of_not_gt fun hIndex => ?_⟩
  obtain ⟨p, q, hpq, hIndex, hAdj⟩ := exists_adjacent_inversion indices (height a) ⟨p, q, hpq, hIndex⟩
  obtain ⟨a', hOrder⟩ := hSwap a p q hpq hIndex hAdj
  have hErase : inversionPairs indices (height a') = (inversionPairs indices (height a)).erase (p, q) := by
    ext ⟨x, y⟩
    simp only [inversionPairs, mem_filter, mem_univ, true_and, mem_erase]
    rw [hOrder]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨hne, hlt⟩, hInv⟩
      · exact (hIndex.asymm hInv).elim
      · exact ⟨hne, hlt, hInv⟩
    · rintro ⟨hne, hlt, hInv⟩
      exact ⟨Or.inr ⟨hne, hlt⟩, hInv⟩
  have hMem : (p, q) ∈ inversionPairs indices (height a) := mem_filter.mpr ⟨mem_univ _, hpq, hIndex⟩
  have hSmall := card_lt_card (erase_ssubset hMem)
  rw [← hErase, hCard] at hSmall
  exact (Nat.find_min hP hSmall) ⟨a', rfl⟩

end

end Uniruledness.AbelianCover
