import Uniruledness.AbelianCover.CompactMorseChartSetsFlow

/-! Finitely many disjoint compact descending disks admit pairwise
disjoint transverse thickenings within their own smooth charts. -/

namespace Uniruledness.AbelianCover

open Metric Function Set Topology

noncomputable section

variable {ι M : Type} [Finite ι] [TopologicalSpace M] [T2Space M]
  {E V : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (V i)]

/-- A uniform positive transverse radius can be chosen in each of
finitely many charts, keeping the whole compact disk and its
thickening disjoint from every other thickening. -/
theorem exists_pairwise_disjoint_compact_disk_chart_thickenings
    (T : ∀ i, OpenPartialHomeomorph (E i × V i) M)
    (B : ∀ i, Set (E i)) (hB : ∀ i, IsCompact (B i))
    (hSrc : ∀ i, B i ×ˢ ({0} : Set (V i)) ⊆ (T i).source)
    (hDisj : Pairwise (fun i j => Disjoint (T i '' (B i ×ˢ ({0} : Set (V i))))
      (T j '' (B j ×ˢ ({0} : Set (V j))))))
    (η : ι → ℝ) (hη : ∀ i, 0 < η i) :
    ∃ ρ : ι → ℝ, (∀ i, 0 < ρ i ∧ ρ i < η i) ∧
      (∀ i, B i ×ˢ closedBall (0 : V i) (ρ i) ⊆ (T i).source) ∧
      Pairwise (fun i j => Disjoint (T i '' (B i ×ˢ closedBall (0 : V i) (ρ i)))
        (T j '' (B j ×ˢ closedBall (0 : V j) (ρ j)))) := by
  let C (i : ι) := T i '' (B i ×ˢ ({0} : Set (V i)))
  have hC (i : ι) : IsCompact (C i) :=
    ((hB i).prod isCompact_singleton).image_of_continuousOn ((T i).continuousOn.mono (hSrc i))
  obtain ⟨O, hO, hSep⟩ := exists_disjoint_open_neighborhoods_of_finite_compacts C hC hDisj
  have hWidths (i : ι) : ∃ r, 0 < r ∧ r < η i ∧
      B i ×ˢ closedBall (0 : V i) r ⊆ (T i).source ∧ T i '' (B i ×ˢ closedBall (0 : V i) r) ⊆ O i := by
    let W := (T i).source ∩ T i ⁻¹' O i
    have hW : IsOpen W := (T i).continuousOn.isOpen_inter_preimage (T i).open_source (hO i).1
    have hB₀ : B i ×ˢ ({0} : Set (V i)) ⊆ W := fun z hz =>
      ⟨hSrc i hz, (hO i).2 (mem_image_of_mem (T i) hz)⟩
    obtain ⟨U, V', hU, hV, hBU, hZero, hUV⟩ := generalized_tube_lemma (hB i) isCompact_singleton hW hB₀
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hZero (mem_singleton 0)))
    let r := min (δ / 2) (η i / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos (hη i))
    have hrη : r < η i := (min_le_right _ _).trans_lt (half_lt_self (hη i))
    have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hProd : B i ×ˢ closedBall (0 : V i) r ⊆ W :=
      (prod_mono hBU ((closedBall_subset_ball hrδ).trans hBall)).trans hUV
    exact ⟨r, hr, hrη, fun z hz => (hProd hz).1, fun y ⟨z, hz, he⟩ => he ▸ (hProd hz).2⟩
  choose ρ hρ hρη hSource hImage using hWidths
  exact ⟨ρ, fun i => ⟨hρ i, hρη i⟩, hSource, fun i j hij => (hSep hij).mono (hImage i) (hImage j)⟩

end

end Uniruledness.AbelianCover
