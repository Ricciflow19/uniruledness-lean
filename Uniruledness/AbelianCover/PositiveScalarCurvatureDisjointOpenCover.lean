import Uniruledness.AbelianCover.OpenSubsetRiemannianMetric
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility

/-! Positive scalar curvature glues across a disjoint
open cover of a smooth manifold. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev V (I : Type*) := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, V I)
private abbrev Metric (I : Type*) [Fintype I] (N : Type*) [TopologicalSpace N] [ChartedSpace (V I) N]
    [IsManifold (Model I) ∞ N] :=
  ContMDiffRiemannianMetric (Model I) ∞ (V I) (TangentSpace (M := N) (Model I))

private theorem preferredChartPullback_opens
    (U : Opens M) (G : Metric I U) (p q x : U)
    (hp : x ∈ (chartAt (V I) p).source) (hq : x ∈ (chartAt (V I) q).source) :
    riemannianPreferredChartMatrix G p (chartAt (V I) p.1 x.1) =
      coordinateMetricPullback (riemannianPreferredChartMatrix G q)
        (realCoordinateChartChange p.1 q.1) (chartAt (V I) p.1 x.1) := by
  let z := chartAt (V I) p x
  have hz : z ∈ (chartAt (V I) p).target := (chartAt (V I) p).map_source hp
  have hNear : realCoordinateChartChange p q =ᶠ[𝓝 z] realCoordinateChartChange p.1 q.1 := by
    filter_upwards [(chartAt (V I) p).open_target.eventually_mem hz] with w hw
    change chartAt (V I) q ((chartAt (V I) p).symm w) =
      chartAt (V I) q.1 ((chartAt (V I) p.1).symm w)
    exact congrArg (chartAt (V I) q.1) ((chartAt (V I) p.1).subtypeRestr_symm_apply ⟨p⟩ hw)
  have he := (riemannianMetricCoordinateMatrix_chartChange G p q x hp hq).symm
  change riemannianPreferredChartMatrix G p z =
    coordinateMetricPullback (riemannianPreferredChartMatrix G q) (realCoordinateChartChange p q) z at he
  change riemannianPreferredChartMatrix G p z = _
  have hz' : chartAt (V I) p.val x.val = z := rfl
  rw [hz']
  exact he.trans (by
    unfold coordinateMetricPullback coordinateJacobianMatrix
    rw [hNear.fderiv_eq, hNear.eq_of_nhds])

set_option maxHeartbeats 5400000 in
/-- A disjoint open cover by two submanifolds with PSC
yields a native PSC metric on the ambient manifold. -/
theorem exists_positiveRiemannianMetric_of_disjoint_open_cover
    (U V₁ : Opens M) (hDisj : Disjoint (U : Set M) (V₁ : Set M))
    (hCover : (U : Set M) ∪ (V₁ : Set M) = univ)
    (G₀ : Metric I U) (G₁ : Metric I V₁)
    (h₀ : ∀ x : U, positiveSmoothCoordinateMetricAt
      (riemannianPreferredChartMatrix G₀ x) (chartAt (V I) x x))
    (h₁ : ∀ x : V₁, positiveSmoothCoordinateMetricAt
      (riemannianPreferredChartMatrix G₁ x) (chartAt (V I) x x)) :
    ∃ G : Metric I M, ∀ x : M,
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (V I) x x) := by
  let p : U ⊕ V₁ → M := Sum.elim Subtype.val Subtype.val
  let W : U ⊕ V₁ → Set M := Sum.elim
    (fun x : U => (chartAt (V I) x.val).source ∩ U)
    (fun x : V₁ => (chartAt (V I) x.val).source ∩ V₁)
  let g : U ⊕ V₁ → (V I → Matrix I I ℝ) :=
    Sum.elim (riemannianPreferredChartMatrix G₀) (riemannianPreferredChartMatrix G₁)
  have hOpen (l : U ⊕ V₁) : IsOpen (W l) := by
    cases l with
    | inl x => exact (chartAt (V I) x.val).open_source.inter U.isOpen
    | inr x => exact (chartAt (V I) x.val).open_source.inter V₁.isOpen
  have hChart (l : U ⊕ V₁) : W l ⊆ (chartAt (V I) (p l)).source := by
    cases l <;> exact inter_subset_left
  have hPoint (q : M) : ∃ l : U ⊕ V₁, p l = q ∧ q ∈ W l := by
    have hq : q ∈ (U : Set M) ∪ (V₁ : Set M) := hCover.symm ▸ mem_univ q
    rcases hq with h | h
    · exact ⟨Sum.inl ⟨q, h⟩, rfl, mem_chart_source (V I) q, h⟩
    · exact ⟨Sum.inr ⟨q, h⟩, rfl, mem_chart_source (V I) q, h⟩
  have hPositive (l : U ⊕ V₁) (q : M) (hq : q ∈ W l) :
      positiveSmoothCoordinateMetricAt (g l) (chartAt (V I) (p l) q) := by
    cases l with
    | inl x =>
      let y : U := ⟨q, hq.2⟩
      have hy : y ∈ (chartAt (V I) x).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hq.1
      exact riemannianMetricCoordinateMatrix_positive_chart_independent G₀ y x y
        (mem_chart_source _ _) hy (h₀ y)
    | inr x =>
      let y : V₁ := ⟨q, hq.2⟩
      have hy : y ∈ (chartAt (V I) x).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hq.1
      exact riemannianMetricCoordinateMatrix_positive_chart_independent G₁ y x y
        (mem_chart_source _ _) hy (h₁ y)
  have hCompat (l k : U ⊕ V₁) (q : M) (hl : q ∈ W l) (hk : q ∈ W k) :
      g l (chartAt (V I) (p l) q) =
        coordinateMetricPullback (g k) (realCoordinateChartChange (p l) (p k)) (chartAt (V I) (p l) q) := by
    rcases l with x | x <;> rcases k with y | y
    · let z : U := ⟨q, hl.2⟩
      have hx : z ∈ (chartAt (V I) x).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hl.1
      have hy : z ∈ (chartAt (V I) y).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hk.1
      exact preferredChartPullback_opens U G₀ x y z hx hy
    · exact (Set.disjoint_left.mp hDisj hl.2 hk.2).elim
    · exact (Set.disjoint_left.mp hDisj hk.2 hl.2).elim
    · let z : V₁ := ⟨q, hl.2⟩
      have hx : z ∈ (chartAt (V I) x).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hl.1
      have hy : z ∈ (chartAt (V I) y).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hk.1
      exact preferredChartPullback_opens V₁ G₁ x y z hx hy
  obtain ⟨G, hG⟩ := exists_riemannianMetric_of_positive_coordinate_atlas p W hOpen
    (fun q => ⟨(hPoint q).choose, (hPoint q).choose_spec.2⟩) hChart g hPositive hCompat
  refine ⟨G, fun q => ?_⟩
  obtain ⟨l, hq, hl⟩ := hPoint q
  have he := (hG l q hl).2
  rw [hq] at he
  exact he

end

end Uniruledness.AbelianCover
