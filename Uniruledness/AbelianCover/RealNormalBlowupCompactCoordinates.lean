import Uniruledness.AbelianCover.NormalizationRealBlowupTopology

/-!
# Compact coordinate domains of the projective real blow-up
-/

namespace Uniruledness.AbelianCover

open Set Function Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev A := U × V
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace

/-- Every nonzero homogeneous vector has a nonzero pivot of maximal
absolute coordinate value. -/
theorem realProjective_exists_maximum_pivot (v : V) (hv : v ≠ 0) :
    ∃ i : Fin 4, 0 < |v i| ∧ ∀ j : Fin 4, |v j| ≤ |v i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 4 => |v j|) Finset.univ_nonempty
  have hi' (j : Fin 4) : |v j| ≤ |v i| := hi j (Finset.mem_univ j)
  refine ⟨i, ?_, hi'⟩
  by_contra h
  have hZero : |v i| = 0 := le_antisymm (le_of_not_gt h) (abs_nonneg _)
  apply hv
  funext j
  have hj := hi' j
  rw [hZero] at hj
  exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))

/-- A maximal pivot puts all affine coordinates into the compact
closed unit ball of the supremum norm. -/
theorem realProjectivePivotCoordinates_norm_le_one (v : V) (i : Fin 4) (hi : 0 < |v i|)
    (hMax : ∀ j : Fin 4, |v j| ≤ |v i|) :
    ‖realProjectivePivotCoordinates i (fun k => v k.val / v i)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro j
  change ‖v (realProjectivePivotOtherEquiv i j).val / v i‖ ≤ 1
  rw [Real.norm_eq_abs, abs_div, div_le_one hi]
  exact hMax _

/-- The affine chart of a projective point whose representative has
maximal pivot is its normalized coordinate ratio. -/
theorem realProjectiveThreeChart_apply_rep (v : V) (hv : v ≠ 0) (i : Fin 4) (hi : v i ≠ 0) :
    realProjectiveThreeChart i (realProjectivePoint v hv) =
      realProjectivePivotCoordinates i (fun k => v k.val / v i) := by
  let z := realProjectivePivotCoordinates i (fun k => v k.val / v i)
  have h : (realProjectiveThreeChart i).symm z = realProjectivePoint v hv := by
    rw [realProjectiveThreeChart_symm]
    apply (realProjectivePoint_eq_iff _ _ _ _).mpr
    exact ⟨(v i)⁻¹, (realProjectiveThreeLift_normalize i v hi).symm⟩
  rw [← h, (realProjectiveThreeChart i).right_inv (by simp)]

/-- A compact set in ordinary coordinates has compact inverse
radial coordinates when the selected projective ratio is bounded. -/
def realNormalBlowupCompactDomain (K : Set A) (i : Fin 4) : Set B :=
  {w | 0 ≤ w.1 ∧ realNormalBlowupAmbientPoint i w ∈ K ∧ ‖w.2.2‖ ≤ 1}

theorem realNormalBlowupCompactDomain_isCompact (K : Set A) (hK : IsCompact K) (i : Fin 4) :
    IsCompact (realNormalBlowupCompactDomain K i) := by
  let C : Set U := Metric.closedBall 0 1
  let f (p : A × U) : B := (p.1.2 i, p.1.1, p.2)
  have hf : Continuous f :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hCompact : IsCompact (f '' (K ×ˢ C)) := (hK.prod (isCompact_closedBall _ _)).image hf
  have hClosed : IsClosed (realNormalBlowupCompactDomain K i) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((hK.isClosed.preimage ((realNormalBlowupAmbientPoint_contDiff i).continuous)).inter
        (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  apply hCompact.of_isClosed_subset hClosed
  intro w hw
  refine ⟨(realNormalBlowupAmbientPoint i w, w.2.2), ⟨hw.2.1, ?_⟩, ?_⟩
  · change w.2.2 ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw.2.2
  · change ((w.1 • realProjectiveThreeLift i w.2.2) i, w.2.1, w.2.2) = w
    have hR : (w.1 • realProjectiveThreeLift i w.2.2) i = w.1 := by simp
    exact Prod.ext hR rfl

theorem realNormalBlowupCompactDomain_halfSpace_isCompact (K : Set A) (hK : IsCompact K) (i : Fin 4) :
    IsCompact ((Subtype.val : H → B) ⁻¹' realNormalBlowupCompactDomain K i) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have h : (Subtype.val : H → B) '' (Subtype.val ⁻¹' realNormalBlowupCompactDomain K i) =
      realNormalBlowupCompactDomain K i := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hw
      exact ⟨⟨w, hw.1⟩, hw, rfl⟩
  rw [h]
  exact realNormalBlowupCompactDomain_isCompact K hK i

end

end Uniruledness.AbelianCover
