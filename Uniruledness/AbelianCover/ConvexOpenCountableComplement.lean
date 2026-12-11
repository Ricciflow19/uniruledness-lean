import Mathlib.Analysis.Normed.Module.Connected

/-!
# Countable deletions from open convex sets
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Convex Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem countable_bad_segment_parameters (c x y : E)
    (hLin : LinearIndependent ℝ ![x, y]) {A : Set E} (hCount : A.Countable) (hx : c + x ∉ A) :
    {t : ℝ | ([c + x -[ℝ] c + t • y] ∩ A).Nonempty}.Countable := by
  apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) hCount
  intro t u htu
  apply disjoint_iff_inter_eq_empty.mpr
  have hPoint : {c + x} ∩ A = ∅ := singleton_inter_eq_empty.mpr hx
  rw [inter_assoc, inter_comm A, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← hPoint]
  exact inter_subset_inter_left _
    (segment_inter_eq_endpoint_of_linearIndependent_of_ne hLin htu.symm c).subset

set_option maxHeartbeats 11000000 in
/-- Removing countably many points from a nonempty open convex set
in real dimension at least two preserves path connectedness. -/
theorem convex_isOpen_sdiff_countable_isPathConnected
    (hDim : 1 < Module.rank ℝ E) {U A : Set E} (hConv : Convex ℝ U) (hU : IsOpen U)
    (hNonempty : U.Nonempty) (hA : A.Countable) : IsPathConnected (U \ A) := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hDim)
  obtain ⟨a, haU, haA⟩ := (hA.dense_compl ℝ).inter_open_nonempty U hU hNonempty
  refine ⟨a, ⟨haU, haA⟩, ?_⟩
  intro b hb
  by_cases hab : a = b
  · subst b
    exact JoinedIn.refl ⟨haU, haA⟩
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have ha : c + -x = a := by simp only [c, x]; module
  have hb' : c + x = b := by simp only [c, x]; module
  have hc : c ∈ U := by
    unfold c
    rw [smul_add]
    exact hConv haU hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank hDim
    (show x ≠ 0 by simpa [x] using sub_ne_zero.mpr (Ne.symm hab))
  have hy' : LinearIndependent ℝ ![-x, y] := by
    convert hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  let S (w : E) : Set ℝ := {t | ([c + w -[ℝ] c + t • y] ∩ A).Nonempty}
  have hBad : (S (-x) ∪ S x).Countable :=
    (countable_bad_segment_parameters c (-x) y hy' hA (ha.symm ▸ haA)).union
      (countable_bad_segment_parameters c x y hy hA (hb'.symm ▸ hb.2))
  let L (t : ℝ) := c + t • y
  have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hOpen : IsOpen (L ⁻¹' U) := hU.preimage hL
  have hNE : (L ⁻¹' U).Nonempty := ⟨0, by simpa [L] using hc⟩
  obtain ⟨t, htU, ht⟩ := (hBad.dense_compl ℝ).inter_open_nonempty (L ⁻¹' U) hOpen hNE
  have hGood (w : E) (hw : w = -x ∨ w = x) : [c + w -[ℝ] L t] ⊆ Aᶜ := by
    apply subset_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inter_eq_empty.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro h
    rcases hw with rfl | rfl
    · exact ht (Or.inl h)
    · exact ht (Or.inr h)
  have hFromA : JoinedIn (U \ A) a (L t) := by
    apply JoinedIn.of_segment_subset
    have hAvoid := hGood (-x) (.inl rfl)
    rw [ha] at hAvoid
    exact fun v hv => ⟨hConv.segment_subset haU htU hv, hAvoid hv⟩
  have hFromB : JoinedIn (U \ A) b (L t) := by
    apply JoinedIn.of_segment_subset
    have hAvoid := hGood x (.inr rfl)
    rw [hb'] at hAvoid
    exact fun v hv => ⟨hConv.segment_subset hb.1 htU hv, hAvoid hv⟩
  exact hFromA.trans hFromB.symm

end

end Uniruledness.AbelianCover
