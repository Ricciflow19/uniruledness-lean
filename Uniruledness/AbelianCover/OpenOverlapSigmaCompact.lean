import Uniruledness.AbelianCover.OpenOverlapGluing
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Countable compact covers of the open pieces of a manifold gluing. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped Manifold

/-- Open subsets of a sigma-compact manifold with a locally compact,
second countable model space are sigma compact. -/
theorem sigmaCompactSpace_manifold_open {M H : Type} [TopologicalSpace M] [SigmaCompactSpace M]
    [TopologicalSpace H] [LocallyCompactSpace H] [SecondCountableTopology H] [ChartedSpace H M]
    (U : Opens M) : SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- A gluing covered by two sigma-compact open pieces is sigma compact. -/
theorem openOverlapGlue_sigmaCompact {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    [SigmaCompactSpace L] [SigmaCompactSpace R] (e : OpenPartialHomeomorph L R) :
    SigmaCompactSpace (OpenOverlapGlue e) := by
  let K : ℕ → Set (OpenOverlapGlue e) := fun n =>
    openOverlapGlueInl e '' compactCovering L n ∪ openOverlapGlueInr e '' compactCovering R n
  refine ⟨⟨K, fun n => ?_, ?_⟩⟩
  · exact ((isCompact_compactCovering L n).image (openOverlapGlueInl_isOpenEmbedding e).continuous).union
      ((isCompact_compactCovering R n).image (openOverlapGlueInr_isOpenEmbedding e).continuous)
  · refine eq_univ_of_forall fun z => ?_
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : x ∈ ⋃ n, compactCovering L n := (iUnion_compactCovering L).symm ▸ mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, Or.inl (mem_image_of_mem _ hn)⟩
    · have hy : y ∈ ⋃ n, compactCovering R n := (iUnion_compactCovering R).symm ▸ mem_univ y
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨n, Or.inr (mem_image_of_mem _ hn)⟩

end Uniruledness.AbelianCover
