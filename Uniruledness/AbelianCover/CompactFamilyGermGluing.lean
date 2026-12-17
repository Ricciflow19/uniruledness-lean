import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Basic

/-! Uniform gluing of compatible germs on a finite compact cover. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped Topology

noncomputable section

/-- Families over a finite compact cover can be glued uniformly near a
common parameter if their germs agree at each point of the cover overlaps. -/
theorem exists_compact_family_glue_of_eventuallyEq
    {P V Y Λ : Type*} [TopologicalSpace P] [T2Space P] [PseudoMetricSpace V] [Finite Λ]
    (F : Λ → P × V → Y) (K : Λ → Set P) (hK : ∀ i, IsCompact (K i))
    (hCover : ∀ p, ∃ i, p ∈ K i) (v₀ : V)
    (hAgree : ∀ i j, ∀ p ∈ K i ∩ K j, F i =ᶠ[𝓝 (p, v₀)] F j) :
    ∃ r > 0, ∃ G : P × V → Y, ∀ i, ∀ p ∈ K i, ∀ v ∈ ball v₀ r,
      G =ᶠ[𝓝 (p, v)] F i := by
  classical
  have hPair (i j : Λ) : ∀ᶠ v in 𝓝 v₀, ∀ p ∈ K i ∩ K j, F i =ᶠ[𝓝 (p, v)] F j := by
    apply ((hK i).inter_right (hK j).isClosed).eventually_forall_of_forall_eventually
    intro p hp
    have hSwap : Tendsto (Prod.swap : V × P → P × V) (𝓝 (v₀, p)) (𝓝 (p, v₀)) :=
      continuous_swap.continuousAt
    exact hSwap.eventually (hAgree i j p hp).eventuallyEq_nhds
  have hAll : ∀ᶠ v in 𝓝 v₀, ∀ i j, ∀ p ∈ K i ∩ K j, F i =ᶠ[𝓝 (p, v)] F j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hPair i)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp hAll
  let G (z : P × V) := F ((hCover z.1).choose) z
  refine ⟨r, hr, G, ?_⟩
  intro i p hp v hv
  have hNear (j : Λ) : ∀ᶠ z : P × V in 𝓝 (p, v), z.1 ∈ K j → F j z = F i z := by
    by_cases h : p ∈ K j
    · exact (hR hv j i p ⟨h, hp⟩).mono fun _ he _ => he
    · have hDisj : ∀ᶠ z : P × V in 𝓝 (p, v), z.1 ∉ K j :=
        continuous_fst.continuousAt.tendsto.eventually ((hK j).isClosed.isOpen_compl.eventually_mem h)
      exact hDisj.mono fun _ hz hj => (hz hj).elim
  filter_upwards [Filter.eventually_all.mpr hNear] with z hz
  exact hz ((hCover z.1).choose) ((hCover z.1).choose_spec)

end

end Uniruledness.AbelianCover
