import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-! Compatible coordinate patches along a compact orbit
segment have a common chart once their common central
curve is embedded. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E M J : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option maxHeartbeats 4100000 in
/-- Smooth chart patches agreeing on overlaps glue near a
compact zero section if their common central map is injective.
The new source contains a common transverse ball over the
whole compact base. -/
theorem exists_glued_chart_along_compact_zero_section_of_model
    {B D H : Type*} [Nonempty B] [TopologicalSpace B] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    [ChartedSpace H (B × V)] (I : ModelWithCorners ℝ D H)
    (T : J → OpenPartialHomeomorph (B × V) M) (U : J → Set (B × V))
    (hU : ∀ j, IsOpen (U j)) (hUT : ∀ j, U j ⊆ (T j).source)
    (hT : ∀ j, ContMDiffOn I (Model E) ∞ (T j) (T j).source)
    (hTi : ∀ j, ContMDiffOn (Model E) I ∞ (T j).symm (T j).target)
    (hAgree : ∀ i j, EqOn (T i) (T j) (U i ∩ U j))
    {K : Set B} (hK : IsCompact K) (γ : B → M) (hγ : InjOn γ K)
    (hCover : ∀ t ∈ K, ∃ j, (t, (0 : V)) ∈ U j)
    (hCenter : ∀ j t, t ∈ K → (t, (0 : V)) ∈ U j → T j (t, 0) = γ t) :
    ∃ (r : ℝ) (W : Set B) (S : OpenPartialHomeomorph (B × V) M),
      0 < r ∧ IsOpen W ∧ K ⊆ W ∧ S.source = W ×ˢ ball 0 r ∧
      S.source ⊆ ⋃ j, U j ∧
      ContMDiffOn I (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) I ∞ S.symm S.target ∧
      (∀ t ∈ K, S (t, 0) = γ t) ∧
      ∀ j, EqOn S (T j) (S.source ∩ U j) := by
  classical
  let Ũ := ⋃ j, U j
  have hŨ : IsOpen Ũ := isOpen_iUnion hU
  let C := K ×ˢ ({0} : Set V)
  have hC : IsCompact C := hK.prod isCompact_singleton
  have hCU : C ⊆ Ũ := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    change v = 0 at hv
    subst v
    exact mem_iUnion.mpr (hCover t ht)
  let g (z : B × V) : M :=
    if h : ∃ j, z ∈ U j then T h.choose z else γ z.1
  have hg (j : J) (z : B × V) (hz : z ∈ U j) : g z = T j z := by
    let h : ∃ i, z ∈ U i := ⟨j, hz⟩
    have heq : g z = T h.choose z := dite_eq_left h
    exact heq.trans (hAgree h.choose j ⟨h.choose_spec, hz⟩)
  have hG (t : B) (ht : t ∈ K) : g (t, 0) = γ t := by
    obtain ⟨j, hj⟩ := hCover t ht
    exact (hg j _ hj).trans (hCenter j t ht hj)
  have hInj : InjOn g C := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩ ⟨s, w⟩ ⟨hs, hw⟩ he
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    rw [hG t ht, hG s hs] at he
    exact Prod.ext (hγ ht hs he) rfl
  have hLoc : IsLocalDiffeomorphOn I (Model E) ∞ g C := by
    intro z
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCU z.property)
    let T' := (T j).restrOpen (U j) (hU j)
    have hz : z.val ∈ T'.source := ⟨hUT j hj, hj⟩
    let P : PartialDiffeomorph I (Model E) (B × V) M ∞ :=
      { toPartialEquiv := T'.toPartialEquiv
        open_source := T'.open_source
        open_target := T'.open_target
        contMDiffOn_toFun := (hT j).mono inter_subset_left
        contMDiffOn_invFun := (hTi j).mono inter_subset_left }
    exact ⟨P, hz, fun x hx => hg j x hx.2⟩
  obtain ⟨S₀, hCS, hSU, _, hSg, hS₀, hS₀i⟩ :=
    exists_openPartialHomeomorph_near_compact I (Model E) g hC hŨ hCU hInj hLoc
  obtain ⟨W, B, hW, hB, hKW, h₀B, hWB⟩ :=
    generalized_tube_lemma hK isCompact_singleton S₀.open_source hCS
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀B (mem_singleton (0 : V))))
  let A := W ×ˢ ball (0 : V) r
  let S := S₀.restrOpen A (hW.prod isOpen_ball)
  have hA : A ⊆ S₀.source := (prod_mono Subset.rfl hrB).trans hWB
  refine ⟨r, W, S, hr, hW, hKW, inter_eq_right.mpr hA, inter_subset_left.trans hSU,
    hS₀.mono inter_subset_left, hS₀i.mono inter_subset_left, ?_, ?_⟩
  · intro t ht
    exact (congrFun hSg (t, 0)).trans (hG t ht)
  · intro j z hz
    exact (congrFun hSg z).trans (hg j z hz.2)

set_option maxHeartbeats 4100000 in
/-- A family of smooth chart patches agreeing on overlaps
glues to one chart near a compact central segment if the
central curve is injective. The new source contains one
common disk of positive radius along the whole segment. -/
theorem exists_glued_chart_along_compact_orbit_of_model
    {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    [ChartedSpace H (ℝ × V)] (I : ModelWithCorners ℝ D H)
    (T : J → OpenPartialHomeomorph (ℝ × V) M) (U : J → Set (ℝ × V))
    (hU : ∀ j, IsOpen (U j)) (hUT : ∀ j, U j ⊆ (T j).source)
    (hT : ∀ j, ContMDiffOn I (Model E) ∞ (T j) (T j).source)
    (hTi : ∀ j, ContMDiffOn (Model E) I ∞ (T j).symm (T j).target)
    (hAgree : ∀ i j, EqOn (T i) (T j) (U i ∩ U j))
    {K : Set ℝ} (hK : IsCompact K) (γ : ℝ → M) (hγ : InjOn γ K)
    (hCover : ∀ t ∈ K, ∃ j, (t, (0 : V)) ∈ U j)
    (hCenter : ∀ j t, t ∈ K → (t, (0 : V)) ∈ U j → T j (t, 0) = γ t) :
    ∃ (r : ℝ) (W : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
      0 < r ∧ IsOpen W ∧ K ⊆ W ∧ S.source = W ×ˢ ball 0 r ∧
      S.source ⊆ ⋃ j, U j ∧
      ContMDiffOn I (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) I ∞ S.symm S.target ∧
      (∀ t ∈ K, S (t, 0) = γ t) ∧
      ∀ j, EqOn S (T j) (S.source ∩ U j) :=
  exists_glued_chart_along_compact_zero_section_of_model I T U hU hUT hT hTi hAgree hK γ hγ hCover hCenter

/-- The normed-space model of compact orbit chart gluing. -/
theorem exists_glued_chart_along_compact_orbit
    (T : J → OpenPartialHomeomorph (ℝ × V) M) (U : J → Set (ℝ × V))
    (hU : ∀ j, IsOpen (U j)) (hUT : ∀ j, U j ⊆ (T j).source)
    (hT : ∀ j, ContMDiffOn (Model (ℝ × V)) (Model E) ∞ (T j) (T j).source)
    (hTi : ∀ j, ContMDiffOn (Model E) (Model (ℝ × V)) ∞ (T j).symm (T j).target)
    (hAgree : ∀ i j, EqOn (T i) (T j) (U i ∩ U j))
    {K : Set ℝ} (hK : IsCompact K) (γ : ℝ → M) (hγ : InjOn γ K)
    (hCover : ∀ t ∈ K, ∃ j, (t, (0 : V)) ∈ U j)
    (hCenter : ∀ j t, t ∈ K → (t, (0 : V)) ∈ U j → T j (t, 0) = γ t) :
    ∃ (r : ℝ) (W : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
      0 < r ∧ IsOpen W ∧ K ⊆ W ∧ S.source = W ×ˢ ball 0 r ∧
      S.source ⊆ ⋃ j, U j ∧
      ContMDiffOn (Model (ℝ × V)) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (Model (ℝ × V)) ∞ S.symm S.target ∧
      (∀ t ∈ K, S (t, 0) = γ t) ∧
      ∀ j, EqOn S (T j) (S.source ∩ U j) :=
  exists_glued_chart_along_compact_orbit_of_model (Model (ℝ × V)) T U hU hUT hT hTi
    hAgree hK γ hγ hCover hCenter

end

end Uniruledness.AbelianCover
