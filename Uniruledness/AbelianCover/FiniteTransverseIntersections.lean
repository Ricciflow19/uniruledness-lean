import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.DiscreteSubset

/-! Complementary-dimensional transverse intersections of
compact smooth submanifolds are finite. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D F X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X]

/-- Regular equations in local coordinates of the same dimension
isolate the points satisfying those equations. -/
theorem isDiscrete_of_locally_regular_equidimensional_zeros
    {S : Set X} (hDim : finrank ℝ D = finrank ℝ F)
    (hLocal : ∀ x ∈ S, ∃ (c : X → D) (g : D → F) (U : Set X),
      U ∈ 𝓝 x ∧ InjOn c U ∧ ContinuousAt c x ∧ ContDiffAt ℝ ∞ g (c x) ∧
      Surjective (fderiv ℝ g (c x)) ∧ ∀ y ∈ S ∩ U, g (c y) = 0) :
    IsDiscrete S := by
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  obtain ⟨c, g, U, hU, hInj, hc, hg, hOnto, hZero⟩ := hLocal x hx
  have hSource : Injective (fderiv ℝ g (c x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr hOnto
  let L := (LinearEquiv.ofBijective (fderiv ℝ g (c x)).toLinearMap
    ⟨hSource, hOnto⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt g (L : D →L[ℝ] F) (c x) :=
    hg.hasStrictFDerivAt_fderiv (by simp)
  let e := hD.toOpenPartialHomeomorph g
  have he : c x ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  have hEq : (e : D → F) = g := rfl
  have hNear : ∀ᶠ y in 𝓝[S] x, y ∈ U ∧ c y ∈ e.source :=
    (eventually_nhdsWithin_of_eventually_nhds hU).and
      (eventually_nhdsWithin_of_eventually_nhds (hc.eventually (e.open_source.eventually_mem he)))
  have hIso : ∀ᶠ y in 𝓝[S] x, y = x := by
    filter_upwards [hNear, self_mem_nhdsWithin] with y hy hyS
    have hG : g (c y) = g (c x) := (hZero y ⟨hyS, hy.1⟩).trans
      (hZero x ⟨hx, mem_of_mem_nhds hU⟩).symm
    exact hInj hy.1 (mem_of_mem_nhds hU) (e.injOn hy.2 he (by rw [hEq]; exact hG))
  exact le_pure_iff.mpr hIso

end

section Manifolds

noncomputable section

variable {D D' F P Q M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ, D) ∞ P] [CompactSpace P]
  [TopologicalSpace Q] [ChartedSpace D' Q] [IsManifold 𝓘(ℝ, D') ∞ Q] [CompactSpace Q]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

/-- Difference of the two maps expressed in source charts at
`x` and `y` and in a target chart at their common value. -/
noncomputable def localIntersectionEquation (e : P → M) (j : Q → M) (x : P) (y : Q) (z : D × D') : F :=
  chartAt F (e x) (e ((chartAt D x).symm z.1)) -
    chartAt F (e x) (j ((chartAt D' y).symm z.2))

set_option maxHeartbeats 3500000 in
/-- If all intersections are transverse in the chart
difference equation and the dimensions are complementary,
the two compact smooth images meet in finitely many points. -/
theorem finite_intersection_of_complementary_transverse_maps
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F)
    (hTrans : ∀ x y, e x = j y → Surjective
      (fderiv ℝ (localIntersectionEquation (F := F) e j x y) (chartAt D x x, chartAt D' y y))) :
    (range e ∩ range j).Finite := by
  let S : Set (P × Q) := {z | e z.1 = j z.2}
  have hS : IsCompact S := (isClosed_eq (he.continuous.comp continuous_fst)
    (hj.continuous.comp continuous_snd)).isCompact
  have hDiscrete : IsDiscrete S := by
    apply isDiscrete_of_locally_regular_equidimensional_zeros
      (D := D × D') (F := F) (by rw [Module.finrank_prod, hDim])
    rintro ⟨x, y⟩ (hxy : e x = j y)
    let c₁ := chartAt D x
    let c₂ := chartAt D' y
    let c := chartAt F (e x)
    let k (z : P × Q) := (c₁ z.1, c₂ z.2)
    let U := c₁.source ×ˢ c₂.source
    have hx : x ∈ c₁.source := mem_chart_source D x
    have hy : y ∈ c₂.source := mem_chart_source D' y
    have hxC : e x ∈ c.source := mem_chart_source F (e x)
    have hyC : j y ∈ c.source := hxy ▸ hxC
    have hU : U ∈ 𝓝 (x, y) := (c₁.open_source.prod c₂.open_source).mem_nhds ⟨hx, hy⟩
    have hK : InjOn k U := fun a ha b hb hh => Prod.ext
      (c₁.injOn ha.1 hb.1 (congrArg Prod.fst hh)) (c₂.injOn ha.2 hb.2 (congrArg Prod.snd hh))
    have hkC : ContinuousAt k (x, y) := ((c₁.continuousAt hx).comp continuousAt_fst).prodMk
      ((c₂.continuousAt hy).comp continuousAt_snd)
    have hci₁ : ContMDiffAt (Model D) (Model D) ∞ c₁.symm (c₁ x) :=
      (contMDiffOn_chart_symm (I := Model D) (n := ∞) (x := x)).contMDiffAt
        (c₁.open_target.mem_nhds (c₁.map_source hx))
    have hci₂ : ContMDiffAt (Model D') (Model D') ∞ c₂.symm (c₂ y) :=
      (contMDiffOn_chart_symm (I := Model D') (n := ∞) (x := y)).contMDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hy))
    have hc₁ : ContMDiffAt (Model F) (Model F) ∞ c (e x) :=
      (contMDiffOn_chart (I := Model F) (n := ∞) (x := e x)).contMDiffAt
        (c.open_source.mem_nhds hxC)
    have hc₂ : ContMDiffAt (Model F) (Model F) ∞ c (j y) :=
      (contMDiffOn_chart (I := Model F) (n := ∞) (x := e x)).contMDiffAt
        (c.open_source.mem_nhds hyC)
    have hLeft : ContDiffAt ℝ ∞ (c ∘ e ∘ c₁.symm) (c₁ x) := by
      have he' : ContMDiffAt (Model D) (Model F) ∞ (c ∘ e) (c₁.symm (c₁ x)) := by
        rw [c₁.left_inv hx]
        exact hc₁.comp x (he x)
      exact (he'.comp (c₁ x) hci₁).contDiffAt
    have hRight : ContDiffAt ℝ ∞ (c ∘ j ∘ c₂.symm) (c₂ y) := by
      have hj' : ContMDiffAt (Model D') (Model F) ∞ (c ∘ j) (c₂.symm (c₂ y)) := by
        rw [c₂.left_inv hy]
        exact hc₂.comp y (hj y)
      exact (hj'.comp (c₂ y) hci₂).contDiffAt
    have hSm : ContDiffAt ℝ ∞ (localIntersectionEquation (F := F) e j x y) (k (x, y)) :=
      (hLeft.comp (k (x, y)) contDiffAt_fst).sub (hRight.comp (k (x, y)) contDiffAt_snd)
    refine ⟨k, localIntersectionEquation (F := F) e j x y, U, hU, hK, hkC, hSm, hTrans x y hxy, ?_⟩
    rintro ⟨u, v⟩ huv
    have heq : e u = j v := huv.1
    change c (e (c₁.symm (c₁ u))) - c (j (c₂.symm (c₂ v))) = 0
    rw [c₁.left_inv huv.2.1, c₂.left_inv huv.2.2]
    exact sub_eq_zero.mpr (congrArg c heq)
  have hFin := hS.finite hDiscrete
  have hRange : range e ∩ range j ⊆ (e ∘ Prod.fst) '' S := by
    rintro z ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), hx.trans hy.symm, hx⟩
  exact (hFin.image _).subset hRange

end

end Manifolds

end Uniruledness.AbelianCover
