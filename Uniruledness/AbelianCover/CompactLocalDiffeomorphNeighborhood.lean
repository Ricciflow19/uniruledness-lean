import Uniruledness.AbelianCover.CompactNormalTube

/-! A compact subset on which a local diffeomorphism is injective has a common inverse chart. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H K P M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace H P] [ChartedSpace K M] [Nonempty P] [T2Space M]

/-- A map which is one-to-one on a compact set and a local
diffeomorphism at each point of that set has one smooth open inverse
on a neighborhood of the whole set. -/
theorem exists_openPartialHomeomorph_near_compact
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (f : P → M) {C R : Set P} (hC : IsCompact C) (hR : IsOpen R) (hCR : C ⊆ R)
    (hInj : InjOn f C) (hLoc : IsLocalDiffeomorphOn I J ∞ f C) :
    ∃ e : OpenPartialHomeomorph P M, C ⊆ e.source ∧ e.source ⊆ R ∧
      e.target = f '' e.source ∧ (e : P → M) = f ∧
      ContMDiffOn I J ∞ e e.source ∧ ContMDiffOn J I ∞ e.symm e.target := by
  obtain ⟨U, hU, hCU, hInjU⟩ := hInj.exists_isOpen_superset hC
    (fun x hx => (hLoc ⟨x, hx⟩).contMDiffAt.continuousAt) (fun x hx => by
      obtain ⟨e, he, hEq⟩ := hLoc ⟨x, hx⟩
      exact ⟨e.source, e.open_source.mem_nhds he, e.toOpenPartialHomeomorph.injOn.congr hEq.symm⟩)
  let V := {x | IsLocalDiffeomorphAt I J ∞ f x}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨e, he, hEq⟩ := hx
    exact mem_of_superset (e.open_source.mem_nhds he) fun _ hy => ⟨e, hy, hEq⟩
  let W := (U ∩ V) ∩ R
  have hCW : C ⊆ W := fun x hx => ⟨⟨hCU hx, hLoc ⟨x, hx⟩⟩, hCR hx⟩
  have hWU : W ⊆ U := fun _ hx => hx.1.1
  obtain ⟨e, hS, hT, hEq, hE, hEi⟩ := exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn
    I J ((hU.inter hV).inter hR) (hInjU.mono hWU)
    (fun x => (show x.1 ∈ W from x.2).1.2)
  exact ⟨e, hS ▸ hCW, hS.symm ▸ inter_subset_right, hT.trans (congrArg (fun s => f '' s) hS).symm, hEq, hE, hEi⟩

end

end Uniruledness.AbelianCover
