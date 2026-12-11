import Mathlib.Analysis.Complex.OpenMapping
import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates

/-!
# Openness of the mixed cubic projection
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The product map which cubes selected complex coordinates is open. -/
theorem mixedCubicBaseCoordinates_isOpenMap (B : Finset I) :
    IsOpenMap (mixedCubicBaseCoordinates B) := by
  let f (i : I) (z : ℂ) := if i ∈ B then z ^ 3 else z
  have hf (i : I) : IsOpenQuotientMap (f i) := by
    by_cases hi : i ∈ B
    · simpa only [f, if_pos hi] using Complex.isOpenQuotientMap_pow 3
    · have hEq : f i = (id : ℂ → ℂ) := by funext z; simp [f, hi]
      rw [hEq]
      refine { surjective := Function.surjective_id, continuous := continuous_id, isOpenMap := ?_ }
      intro U hU
      rwa [Set.image_id]
  exact IsOpenMap.piMap (fun i => (hf i).isOpenMap) (.of_forall fun i => (hf i).surjective)

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map with the mixed cubic normal form in ordinary open charts
is open, including at its ramification points. -/
theorem isOpenMap_of_local_cubicNormalForm (f : Y → Z)
    (h : ∀ y, ∃ (B : Finset I) (a : (I → ℂ) → Z)
      (e : OpenPartialHomeomorph (I → ℂ) (I → ℂ)) (chart : OpenPartialHomeomorph Y (I → ℂ)),
      IsOpenEmbedding a ∧ y ∈ chart.source ∧ ∀ᶠ v in 𝓝 (chart y),
        mixedCubicBaseCoordinates B v ∈ e.target ∧
        f (chart.symm v) = a (e.symm (mixedCubicBaseCoordinates B v))) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨B, a, e, chart, ha, hSource, hModel⟩ := h y
  let c := mixedCubicBaseCoordinates B
  have hAt : chart.symm (chart y) ∈ U := by rwa [chart.left_inv hSource]
  have hNear : ∀ᶠ v in 𝓝 (chart y), chart.symm v ∈ U :=
    (chart.symm.continuousAt (chart.map_source hSource)).eventually (hU.eventually_mem hAt)
  obtain ⟨W, hW, hOW, hPt⟩ := mem_nhds_iff.mp (hNear.and hModel)
  have hIn : c '' W ⊆ e.symm.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hW hv).2.1
  have hOpen : IsOpen (a '' (e.symm '' (c '' W))) := ha.isOpenMap _
    (e.symm.isOpen_image_of_subset_source ((mixedCubicBaseCoordinates_isOpenMap B) _ hOW) hIn)
  have hCenter : f y ∈ a '' (e.symm '' (c '' W)) := by
    refine ⟨e.symm (c (chart y)), ⟨c (chart y), ⟨chart y, hPt, rfl⟩, rfl⟩, ?_⟩
    have hEq := (hW hPt).2.2
    rw [chart.left_inv hSource] at hEq
    exact hEq.symm
  apply mem_of_superset (hOpen.eventually_mem hCenter)
  rintro _ ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  exact ⟨chart.symm v, (hW hv).1, (hW hv).2.2⟩

end

end Uniruledness.AbelianCover
