import Uniruledness.AbelianCover.ToricBranchCrossingChamberData
import Uniruledness.AbelianCover.ToricBranchFixedMovingMeridians
import Uniruledness.AbelianCover.ToricBranchMovingMeridianAcrossCrossing

/-!
# Propagating the actual meridian classes through the six crossings
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

abbrev toricBranchChamberMeridianClass (i : Fin 4) (n : Fin 7) :=
  toricBranchFixedMovingMeridianClass i (toricBranchChamberParameters i n)

private theorem chamber_meridian_transport_to_nearby (j : Fin 6) (i : Fin 4)
    (p q : ToricBranchMeridianParameters i)
    (hp : (toricBranchCrossingChamberPoint j.castSucc : ℝ) < p.val.1 ∧
      p.val.1 < (toricBranchCrossingAbscissa j : ℝ))
    (hq : (toricBranchCrossingAbscissa j : ℝ) < q.val.1 ∧ q.val.1 < (toricBranchCrossingChamberPoint j.succ : ℝ)) :
    toricBranchChamberMeridianClass i j.castSucc = toricBranchFixedMovingMeridianClass i p ∧
      toricBranchFixedMovingMeridianClass i q = toricBranchChamberMeridianClass i j.succ := by
  have hl : (toricBranchCrossingChamberPoint j.castSucc : ℝ) < (toricBranchCrossingAbscissa j : ℝ) := by
    exact_mod_cast (toricBranchCrossingAbscissa_between_chamberPoints j).1
  have hr : (toricBranchCrossingAbscissa j : ℝ) < (toricBranchCrossingChamberPoint j.succ : ℝ) := by
    exact_mod_cast (toricBranchCrossingAbscissa_between_chamberPoints j).2
  constructor
  · exact toricBranchFixedMovingMeridianClass_eq_of_no_collision i _ p hp.1.le
      (toricBranchChamber_subinterval_no_collision j i le_rfl (hp.2.trans hr).le (.inl hp.2))
  · exact toricBranchFixedMovingMeridianClass_eq_of_no_collision i q _ hq.2.le
      (toricBranchChamber_subinterval_no_collision j i (hl.trans hq.1).le le_rfl (.inr hq.1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 47000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each actual crossing the two labeled classes persist on both
sides, and their two classes at the fixed basepoint commute. -/
theorem toricBranchCrossing_meridian_relations (j : Fin 6) (i k : Fin 4) (hik : i ≠ k)
    (hLabels : toricBranchCrossingLabels j = (i, k) ∨ toricBranchCrossingLabels j = (k, i)) :
    toricBranchChamberMeridianClass i j.castSucc = toricBranchChamberMeridianClass i j.succ ∧
      toricBranchChamberMeridianClass k j.castSucc = toricBranchChamberMeridianClass k j.succ ∧
      Commute (toricBranchChamberMeridianClass i j.castSucc) (toricBranchChamberMeridianClass k j.castSucc) := by
  obtain ⟨ρ, hρ, f, hf⟩ := toricBranchAffineCrossing_has_punctured_bidisk i k hik
  obtain ⟨x₀, x₁, hLeft, hRight, hNear⟩ :=
    toricBranchCrossing_exists_nearby_parameters j i k hik hLabels hρ
  obtain ⟨⟨p₀, hp₀, hSmallp₀⟩, ⟨q₀, hq₀, hSmallq₀⟩⟩ := hNear x₀ (Or.inl rfl)
  obtain ⟨⟨p₁, hp₁, hSmallp₁⟩, ⟨q₁, hq₁, hSmallq₁⟩⟩ := hNear x₁ (Or.inr rfl)
  obtain ⟨hP₀, hP₁⟩ := chamber_meridian_transport_to_nearby j i p₀ p₁
    (hp₀.symm ▸ hLeft) (hp₁.symm ▸ hRight)
  obtain ⟨hQ₀, hQ₁⟩ := chamber_meridian_transport_to_nearby j k q₀ q₁
    (hq₀.symm ▸ hLeft) (hq₁.symm ▸ hRight)
  let f' := f.comp ⟨Prod.swap, continuous_swap⟩
  have hf' (v : puncturedComplexDisk ρ × puncturedComplexDisk ρ) : (f' v).val = toricComplexVertexMap 2
      ![((toricBranchAffineCrossingChart k i hik.symm).symm (v.1.val, v.2.val)).1, 1,
        ((toricBranchAffineCrossingChart k i hik.symm).symm (v.1.val, v.2.val)).2] := by
    change (f v.swap).val = _
    rw [hf, toricBranchAffineCrossingChart_swap_symm] <;> rfl
  let Bp := toricBranchSectionReference p₀.val.1 p₁.val.1
  let Bq := toricBranchSectionReference q₀.val.1 q₁.val.1
  let Bpq := toricBranchSectionReference p₀.val.1 q₀.val.1
  have hBp := toricBranchSectionReference_below p₀.val.1 p₁.val.1
  have hBq := toricBranchSectionReference_below q₀.val.1 q₁.val.1
  have hBpq := toricBranchSectionReference_below p₀.val.1 q₀.val.1
  have hP := toricBranchFixedMovingMeridianClass_eq_of_transport i p₀ p₁ Bp hBp
    (toricBranchMovingMeridian_across_crossing i k hik p₀ p₁ hSmallp₀ hSmallp₁ f hf Bp hBp)
  have hQ := toricBranchFixedMovingMeridianClass_eq_of_transport k q₀ q₁ Bq hBq
    (toricBranchMovingMeridian_across_crossing k i hik.symm q₀ q₁ hSmallq₀ hSmallq₁ f' hf' Bq hBq)
  have hComm := toricBranchFixedMovingMeridianClass_commute_of_transport i k p₀ q₀ Bpq hBpq
    (toricBranchMovingMeridians_commute_near_crossing i k hik p₀ q₀ hSmallp₀ hSmallq₀ f hf Bpq hBpq)
  exact ⟨hP₀.trans (hP.trans hP₁), hQ₀.trans (hQ.trans hQ₁), hP₀.symm ▸ hQ₀.symm ▸ hComm⟩

private theorem movingMeridianClass_adjacent_chambers (i : Fin 4) (j : Fin 6) :
    toricBranchChamberMeridianClass i j.castSucc = toricBranchChamberMeridianClass i j.succ := by
  let pair := toricBranchCrossingLabels j
  have hDistinct := toricBranchCrossingLabels_distinct j
  by_cases h₀ : i = pair.1
  · subst i
    exact (toricBranchCrossing_meridian_relations j pair.1 pair.2 hDistinct (.inl (Prod.eta pair).symm)).1
  by_cases h₁ : i = pair.2
  · subst i
    exact (toricBranchCrossing_meridian_relations j pair.1 pair.2 hDistinct (.inl (Prod.eta pair).symm)).2.1
  apply toricBranchFixedMovingMeridianClass_eq_of_no_collision i _ _
  · change (toricBranchCrossingChamberPoint j.castSucc : ℝ) ≤ (toricBranchCrossingChamberPoint j.succ : ℝ)
    exact_mod_cast ((toricBranchCrossingAbscissa_between_chamberPoints j).1.trans
      (toricBranchCrossingAbscissa_between_chamberPoints j).2).le
  · intro k hk h
    have hL : toricBranchCrossingChamberPoint j.castSucc ≤ toricBranchArrangementCollision i k := by
      have hl := h.1
      change (toricBranchCrossingChamberPoint j.castSucc : ℝ) ≤ (toricBranchArrangementCollision i k : ℝ) at hl
      exact_mod_cast hl
    have hR : toricBranchArrangementCollision i k ≤ toricBranchCrossingChamberPoint j.succ := by
      have hr := h.2
      change (toricBranchArrangementCollision i k : ℝ) ≤ (toricBranchCrossingChamberPoint j.succ : ℝ) at hr
      exact_mod_cast hr
    rcases (toricBranchCrossingChamber_contains_collision_iff j i k hk.symm).mp ⟨hL, hR⟩ with hEq | hEq
    · exact h₀ (congrArg Prod.fst hEq).symm
    · exact h₁ (congrArg Prod.snd hEq).symm

/-- At a fixed basepoint, the four meridians commute after all six
actual crossings have been accounted for. -/
theorem toricBranchChamberMeridianClasses_commute (i k : Fin 4) :
    Commute (toricBranchChamberMeridianClass i 5) (toricBranchChamberMeridianClass k 5) := by
  have hChain (a : Fin 4) (n : ℕ) (hn : n < 7) : toricBranchChamberMeridianClass a ⟨n, hn⟩ = toricBranchChamberMeridianClass a 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < 6 := by omega
      exact (movingMeridianClass_adjacent_chambers a ⟨n, hlt⟩).symm.trans (ih (by omega))
  have hClass (a : Fin 4) (j : Fin 7) : toricBranchChamberMeridianClass a j = toricBranchChamberMeridianClass a 5 :=
    (hChain a j.val j.isLt).trans ((hChain a 5 (by decide)).symm)
  by_cases hik : i = k
  · subst k
    exact Commute.refl _
  obtain ⟨j, hj⟩ := toricBranchCrossingLabels_cover i k hik
  have h := (toricBranchCrossing_meridian_relations j i k hik hj).2.2
  rwa [hClass i j.castSucc, hClass k j.castSucc] at h

end

end Uniruledness.AbelianCover
