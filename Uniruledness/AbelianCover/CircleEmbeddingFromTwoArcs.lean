import Uniruledness.AbelianCover.RotationalClutchingFrame

/-! Two embedded arcs meeting only at the appropriate
endpoints give an embedded circle. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {x y : Y}

set_option maxHeartbeats 6500000 in
/-- Concatenation of two arcs that agree only at their
opposite endpoints descends to a closed circle embedding. -/
theorem exists_closedEmbedding_circle_of_two_arcs
    (p : Path x y) (q : Path y x) (hp : Injective p) (hq : Injective q)
    (hmeet : ∀ s t : I, p s = q t → (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∃ g : C(AddCircle (1 : ℝ), Y), IsClosedEmbedding g ∧
      g.comp unitIntervalCircle = (p.trans q).toContinuousMap := by
  let γ := p.trans q
  obtain ⟨g, hg⟩ := exists_circle_map_of_periodic_interval γ.toContinuousMap
    (γ.source.trans γ.target.symm)
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hUnique (s t : I) (hs : s.val < 1) (ht : t.val < 1) (he : γ s = γ t) : s = t := by
    change (p.trans q) s = (p.trans q) t at he
    rw [Path.trans_apply, Path.trans_apply] at he
    split_ifs at he with h₁ h₂ h₃
    · apply Subtype.ext
      have e := congrArg Subtype.val (hp he)
      change 2 * s.val = 2 * t.val at e
      linarith
    · exfalso
      rcases hmeet _ _ he with h | h
      · have hq1 := congrArg Subtype.val h.2
        change 2 * t.val - 1 = 1 at hq1
        linarith
      · have hq0 := congrArg Subtype.val h.2
        change 2 * t.val - 1 = 0 at hq0
        exact h₂ (by linarith)
    · exfalso
      rcases hmeet _ _ he.symm with h | h
      · have hq1 := congrArg Subtype.val h.2
        change 2 * s.val - 1 = 1 at hq1
        linarith
      · have hq0 := congrArg Subtype.val h.2
        change 2 * s.val - 1 = 0 at hq0
        exact h₁ (by linarith)
    · apply Subtype.ext
      have e := congrArg Subtype.val (hq he)
      change 2 * s.val - 1 = 2 * t.val - 1 at e
      linarith
  have hRep (a : AddCircle (1 : ℝ)) : ∃ t : I, t.val < 1 ∧ unitIntervalCircle t = a := by
    let u := AddCircle.equivIco (1 : ℝ) 0 a
    exact ⟨⟨u.val, u.property.1, by simpa using u.property.2.le⟩,
      by simpa using u.property.2, (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply a⟩
  have hG : Injective g := by
    intro a b h
    obtain ⟨s, hs, rfl⟩ := hRep a
    obtain ⟨t, ht, rfl⟩ := hRep b
    have he (u : I) : g (unitIntervalCircle u) = γ u :=
      congrArg (fun ψ : C(I, Y) => ψ u) hg
    rw [he, he] at h
    exact congrArg unitIntervalCircle (hUnique s t hs ht h)
  exact ⟨g, g.continuous.isClosedEmbedding hG, hg⟩

end

end Uniruledness.AbelianCover
