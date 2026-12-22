import Uniruledness.AbelianCover.BoundaryCollarShrink
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Normed.Group.Basic

/-! Compact disjoint cores have disjoint open neighborhoods, and
their framed tubes can be uniformly narrowed into them. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology

noncomputable section

/-- A finite collection of disjoint closed subsets of a normal
space has pairwise disjoint open neighborhoods. -/
theorem exists_disjoint_open_neighborhoods_of_finite_closed_family {ι X : Type*}
    [Finite ι] [TopologicalSpace X] [NormalSpace X]
    (K : ι → Set X) (hK : ∀ i, IsClosed (K i))
    (hDisj : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have hD : Pairwise (fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hK i) (hK j) (hDisj hij)
  exact hD.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (K i))

/-- Restrict a tube about a compact core to have its entire target
in a prescribed open neighborhood of the core. -/
theorem exists_tube_restriction_into_open {P V M : Type*}
    [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup V] [TopologicalSpace M]
    (tube : OpenPartialHomeomorph (P × V) M) {R : ℝ} (hR : 0 < R)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R)
    {O : Set M} (hO : IsOpen O) (hCore : ∀ p, tube (p, 0) ∈ O) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ t : OpenPartialHomeomorph (P × V) M,
      t.source = univ ×ˢ ball (0 : V) r ∧ t.target ⊆ O ∧
      t.target ⊆ tube.target ∧ (t : P × V → M) = tube ∧ (t.symm : M → P × V) = tube.symm := by
  let S := tube.source ∩ tube ⁻¹' O
  have hS : IsOpen S := tube.continuousOn.isOpen_inter_preimage tube.open_source hO
  have h₀ (p : P) : (p, (0 : V)) ∈ S :=
    ⟨hSource.symm ▸ ⟨mem_univ _, mem_ball_self hR⟩, hCore p⟩
  obtain ⟨V₀, hV₀, hV₀S⟩ := exists_product_open_slice_subset (0 : V) hS h₀
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp V₀.isOpen 0 hV₀
  let r := min ε (R / 2)
  have hr : 0 < r := lt_min hε (by positivity)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  let A := (univ : Set P) ×ˢ ball (0 : V) r
  have hA : IsOpen A := isOpen_univ.prod isOpen_ball
  have hAS : A ⊆ S := (prod_mono_right ((ball_subset_ball (min_le_left _ _)).trans hεV)).trans hV₀S
  let t := tube.restrOpen A hA
  have ht : t.source = A := (tube.restrOpen_source A hA).trans (inter_eq_right.mpr (fun _ hz => (hAS hz).1))
  refine ⟨r, hr, hrR, t, ht, ?_, ?_, rfl, rfl⟩
  · intro y hy
    have hs := hAS (ht ▸ t.map_target hy)
    have he : tube (t.symm y) = y := t.right_inv hy
    exact he ▸ hs.2
  · intro y hy
    have hs := (hAS (ht ▸ t.map_target hy)).1
    exact (t.right_inv hy) ▸ tube.map_source hs

end

end Uniruledness.AbelianCover
