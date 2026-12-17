import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Finite compact coordinate cores with open interiors still covering. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped Topology

noncomputable section

variable {P X : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- If every point lies in a chart with a specified coordinate germ,
finitely many compact chart cores suffice, with their open inner balls
still covering the manifold. Each core lies inside the specified germ. -/
theorem exists_finite_compact_chart_cores
    (C : P → OpenPartialHomeomorph P X) (hc : ∀ p, p ∈ (C p).source)
    (U : P → Set X) (hU : ∀ p, U p ∈ 𝓝 (C p p)) :
    ∃ (P₀ : Finset P) (r : P → ℝ),
      (∀ p, 0 < r p) ∧
      (∀ p ∈ P₀, closedBall (C p p) (r p) ⊆ (C p).target ∩ U p) ∧
      (∀ p ∈ P₀, IsCompact (closedBall (C p p) (r p))) ∧
      ∀ x : P, ∃ p ∈ P₀, x ∈ (C p).source ∧ C p x ∈ ball (C p p) (r p) := by
  classical
  have hNear (p : P) : (C p).target ∩ U p ∈ 𝓝 (C p p) :=
    inter_mem ((C p).open_target.mem_nhds ((C p).map_source (hc p))) (hU p)
  choose r₀ hR₀ hRSub using fun p => Metric.mem_nhds_iff.mp (hNear p)
  let r (p : P) := r₀ p / 2
  have hr (p : P) : 0 < r p := half_pos (hR₀ p)
  let A (p : P) := (C p).source ∩ C p ⁻¹' ball (C p p) (r p)
  have hA (p : P) : IsOpen (A p) := (C p).isOpen_inter_preimage isOpen_ball
  have hCover : (univ : Set P) ⊆ ⋃ p, A p := fun x _ =>
    mem_iUnion.mpr ⟨x, hc x, mem_ball_self (hr x)⟩
  obtain ⟨P₀, hP₀⟩ := isCompact_univ.elim_finite_subcover A hA hCover
  refine ⟨P₀, r, hr, fun p _ => (closedBall_subset_ball (half_lt_self (hR₀ p))).trans (hRSub p),
    fun _ _ => isCompact_closedBall _ _, ?_⟩
  intro x
  have hx := hP₀ (mem_univ x)
  obtain ⟨p, hx'⟩ := mem_iUnion.mp hx
  obtain ⟨hp, hxA⟩ := mem_iUnion.mp hx'
  exact ⟨p, hp, hxA.1, hxA.2⟩

end

end Uniruledness.AbelianCover
