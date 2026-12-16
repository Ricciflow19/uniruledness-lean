import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-! The algebraic relator operations used to replace an
auxiliary trivial attaching word by a chosen generator. -/

namespace Uniruledness.AbelianCover

open Group Relation Set Subgroup

variable {G : Type*} [Group G]

/-- Slide the distinguished relator over one retained relator,
allowing either orientation and a choice of conjugating path. -/
def RelatorSlide (r : Set G) (a b : G) : Prop :=
  ∃ (v w : G), w ∈ r ∧
    (b = a * (v * w * v⁻¹) ∨ b = a * (v * w⁻¹ * v⁻¹))

private theorem relatorSlide_factor_mem_normalClosure {r : Set G} {a b : G}
    (h : RelatorSlide r a b) : a⁻¹ * b ∈ normalClosure r := by
  obtain ⟨v, w, hw, h | h⟩ := h
  · rw [h, inv_mul_cancel_left]
    exact conjugatesOfSet_subset_normalClosure
      (mem_conjugatesOfSet_iff.mpr ⟨w, hw, isConj_iff.mpr ⟨v, rfl⟩⟩)
  · rw [h, inv_mul_cancel_left]
    have he : (v * w * v⁻¹)⁻¹ = v * w⁻¹ * v⁻¹ := by group
    rw [← he]
    exact inv_mem (conjugatesOfSet_subset_normalClosure
      (mem_conjugatesOfSet_iff.mpr ⟨w, hw, isConj_iff.mpr ⟨v, rfl⟩⟩))

/-- A homomorphism that kills the retained relators cannot
distinguish the original relator from its slide. -/
theorem RelatorSlide.map_eq_of_retained_eq_one {H : Type*} [Group H]
    {r : Set G} {a b : G} (h : RelatorSlide r a b) (F : G →* H)
    (hF : ∀ w ∈ r, F w = 1) : F a = F b := by
  obtain ⟨v, w, hw, rfl | rfl⟩ := h <;> simp [map_mul, hF w hw]

/-- A slide preserves the presented group relations, expressed
as equality of normal closures before and after the slide. -/
theorem RelatorSlide.normalClosure_insert_eq {r : Set G} {a b : G}
    (h : RelatorSlide r a b) : normalClosure (insert a r) = normalClosure (insert b r) := by
  have hFactor := relatorSlide_factor_mem_normalClosure h
  have hL := normalClosure_mono (subset_insert a r)
  have hR := normalClosure_mono (subset_insert b r)
  apply le_antisymm <;> apply normalClosure_le_normal
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · have hB : b ∈ normalClosure (insert b r) := subset_normalClosure (mem_insert b r)
      have hA := mul_mem hB (inv_mem (hR hFactor))
      have he : b * (x⁻¹ * b)⁻¹ = x := by group
      exact he ▸ hA
    · exact hR (subset_normalClosure hx)
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · have hA : a ∈ normalClosure (insert a r) := subset_normalClosure (mem_insert a r)
      have hB := mul_mem hA (hL hFactor)
      simpa using hB
    · exact hL (subset_normalClosure hx)

/-- Starting from any distinguished relator, multiplication by
an element of the normal closure of the retained relators is
realizable by a finite sequence of slides over those relators. -/
theorem exists_relator_slide_sequence_of_mem_normalClosure {r : Set G} {w : G}
    (hw : w ∈ normalClosure r) (a : G) :
    ReflTransGen (RelatorSlide r) a (a * w) := by
  suffices H : (∀ a : G, ReflTransGen (RelatorSlide r) a (a * w)) ∧
      (∀ a : G, ReflTransGen (RelatorSlide r) a (a * w⁻¹)) from H.1 a
  induction hw using closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, he⟩ := mem_conjugatesOfSet_iff.mp hx
    obtain ⟨q, rfl⟩ := isConj_iff.mp he
    refine ⟨fun a => ReflTransGen.single ⟨q, v, hv, Or.inl rfl⟩, fun a => ?_⟩
    exact ReflTransGen.single ⟨q, v, hv, Or.inr (by group)⟩
  | one =>
    constructor <;> intro a <;> simpa using (ReflTransGen.refl : ReflTransGen (RelatorSlide r) a a)
  | mul x y _ _ hx hy =>
    constructor
    · intro a
      simpa only [mul_assoc] using (hx.1 a).trans (hy.1 (a * x))
    · intro a
      simpa only [mul_inv_rev, mul_assoc] using (hy.2 a).trans (hx.2 (a * y⁻¹))
  | inv x _ hx =>
    exact ⟨hx.2, fun a => by simpa only [inv_inv] using hx.1 a⟩

/-- A finite sequence of slides changes only the distinguished
relator and preserves the full normal closure. -/
theorem normalClosure_insert_eq_of_relator_slides {r : Set G} {a b : G}
    (h : ReflTransGen (RelatorSlide r) a b) : normalClosure (insert a r) = normalClosure (insert b r) := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.normalClosure_insert_eq

/-- In a presentation of the trivial group, any chosen
generator can be made the distinguished relator by slides
starting from an auxiliary trivial relator. -/
theorem exists_relator_slides_from_trivial_word_to_generator {ι : Type*}
    (r : Set (FreeGroup ι)) [Subsingleton (PresentedGroup r)] (j : ι) :
    ReflTransGen (RelatorSlide r) 1 (FreeGroup.of j) ∧
      normalClosure (insert (FreeGroup.of j) r) = normalClosure r := by
  have he : PresentedGroup.mk r (FreeGroup.of j) = 1 := Subsingleton.elim _ _
  have hw := PresentedGroup.mk_eq_one_iff.mp he
  have h : ReflTransGen (RelatorSlide r) 1 (FreeGroup.of j) := by
    simpa only [one_mul] using exists_relator_slide_sequence_of_mem_normalClosure hw 1
  have hOne : normalClosure (insert (1 : FreeGroup ι) r) = normalClosure r := by
    refine le_antisymm (normalClosure_le_normal ?_) (normalClosure_mono (subset_insert _ _))
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact one_mem _
    · exact subset_normalClosure hx
  exact ⟨h, (normalClosure_insert_eq_of_relator_slides h).symm.trans hOne⟩

end Uniruledness.AbelianCover
