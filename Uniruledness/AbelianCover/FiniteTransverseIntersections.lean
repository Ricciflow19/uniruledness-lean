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

/-- The difference equation in chosen smooth intersection charts. -/
def intersectionEquationInCharts
    (e : P → M) (j : Q → M) (c₁ : OpenPartialHomeomorph P D)
    (c₂ : OpenPartialHomeomorph Q D') (c : OpenPartialHomeomorph M F) (z : D × D') : F :=
  c (e (c₁.symm z.1)) - c (j (c₂.symm z.2))

/-- Transversality at an intersection is surjectivity of the
differential of the difference equation in smooth charts. -/
def IsTransverseIntersectionAt (e : P → M) (j : Q → M) (x : P) (y : Q) : Prop :=
  ∃ (c₁ : OpenPartialHomeomorph P D) (c₂ : OpenPartialHomeomorph Q D')
      (c : OpenPartialHomeomorph M F),
    x ∈ c₁.source ∧ y ∈ c₂.source ∧ e x ∈ c.source ∧ j y ∈ c.source ∧
    ContMDiffOn (Model D) (Model D) ∞ c₁.symm c₁.target ∧
    ContMDiffOn (Model D') (Model D') ∞ c₂.symm c₂.target ∧
    ContMDiffOn (Model F) (Model F) ∞ c c.source ∧
    ContMDiffOn (Model F) (Model F) ∞ c.symm c.target ∧
    Surjective (fderiv ℝ (intersectionEquationInCharts e j c₁ c₂ c) (c₁ x, c₂ y))

omit [CompactSpace P] [CompactSpace Q] [T2Space M] in
/-- Transversality requires the two source dimensions
to sum to at least the target dimension. -/
theorem IsTransverseIntersectionAt.finrank_le {e : P → M} {j : Q → M} {x : P} {y : Q}
    (h : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y) :
    finrank ℝ F ≤ finrank ℝ D + finrank ℝ D' := by
  obtain ⟨c₁, c₂, c, _, _, _, _, _, _, _, _, hs⟩ := h
  have he := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (intersectionEquationInCharts e j c₁ c₂ c) (c₁ x, c₂ y)).toLinearMap) hs
  rwa [Module.finrank_prod] at he

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ F]
  [IsManifold (Model D) ∞ P] [IsManifold (Model D') ∞ Q]
  [IsManifold (Model F) ∞ M] [CompactSpace P] [CompactSpace Q] [T2Space M] in
/-- Interchanging the two submanifolds preserves transversality. -/
theorem IsTransverseIntersectionAt.symm {e : P → M} {j : Q → M} {x : P} {y : Q}
    (h : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y)
    (he : ContMDiff (Model D) (Model F) ∞ e)
    (hj : ContMDiff (Model D') (Model F) ∞ j) :
    IsTransverseIntersectionAt (D := D') (D' := D) (F := F) j e y x := by
  obtain ⟨c₁, c₂, c, hx, hy, hxC, hyC, hc₁, hc₂, hc, hci, hSurj⟩ := h
  refine ⟨c₂, c₁, c, hy, hx, hyC, hxC, hc₂, hc₁, hc, hci, ?_⟩
  let g := intersectionEquationInCharts e j c₁ c₂ c
  let P := ContinuousLinearEquiv.prodComm ℝ D' D
  let b := (c₂ y, c₁ x)
  have hLeft : ContDiffAt ℝ ∞ (c ∘ e ∘ c₁.symm) (c₁ x) := by
    have h := (hc.contMDiffAt (c.open_source.mem_nhds hxC)).comp x (he x)
    have h' := hc₁.contMDiffAt (c₁.open_target.mem_nhds (c₁.map_source hx))
    exact ((show ContMDiffAt (Model D) (Model F) ∞ (c ∘ e) (c₁.symm (c₁ x)) by
      rwa [c₁.left_inv hx]).comp (c₁ x) h').contDiffAt
  have hRight : ContDiffAt ℝ ∞ (c ∘ j ∘ c₂.symm) (c₂ y) := by
    have h := (hc.contMDiffAt (c.open_source.mem_nhds hyC)).comp y (hj y)
    have h' := hc₂.contMDiffAt (c₂.open_target.mem_nhds (c₂.map_source hy))
    exact ((show ContMDiffAt (Model D') (Model F) ∞ (c ∘ j) (c₂.symm (c₂ y)) by
      rwa [c₂.left_inv hy]).comp (c₂ y) h').contDiffAt
  have hSmooth : ContDiffAt ℝ ∞ g (c₁ x, c₂ y) := by
    change ContDiffAt ℝ ∞ (fun z : D × D' =>
      (c ∘ e ∘ c₁.symm) z.1 - (c ∘ j ∘ c₂.symm) z.2) (c₁ x, c₂ y)
    exact (hLeft.comp (c₁ x, c₂ y) contDiffAt_fst).sub (hRight.comp (c₁ x, c₂ y) contDiffAt_snd)
  have hDiff : DifferentiableAt ℝ g (P b) := hSmooth.differentiableAt (by simp)
  have hDer := (hDiff.hasFDerivAt.comp b P.hasFDerivAt).neg
  have hEq : intersectionEquationInCharts j e c₂ c₁ c = fun z => -g (P z) := by
    funext z
    exact (neg_sub _ _).symm
  change Surjective (fderiv ℝ (intersectionEquationInCharts j e c₂ c₁ c) b)
  rw [hEq]
  change Surjective (fderiv ℝ (-(g ∘ P)) b)
  rw [hDer.fderiv]
  intro w
  obtain ⟨v, hv⟩ := hSurj (-w)
  refine ⟨P.symm v, ?_⟩
  change -(fderiv ℝ g (P b) (P (P.symm v))) = w
  rw [P.apply_symm_apply]
  exact (congrArg Neg.neg hv).trans (neg_neg w)

/-- Difference of the two maps expressed in their canonical charts. -/
def localIntersectionEquation (e : P → M) (j : Q → M) (x : P) (y : Q) (z : D × D') : F :=
  intersectionEquationInCharts e j (chartAt D x) (chartAt D' y) (chartAt F (e x)) z

set_option maxHeartbeats 3500000 in
/-- Complementary-dimensional compact smooth images meet in a
finite set when their intersections are transverse. -/
theorem finite_intersection_of_complementary_transverse_maps_in_charts
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F)
    (hTrans : ∀ x y, e x = j y → IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y) :
    (range e ∩ range j).Finite := by
  let S : Set (P × Q) := {z | e z.1 = j z.2}
  have hS : IsCompact S := (isClosed_eq (he.continuous.comp continuous_fst)
    (hj.continuous.comp continuous_snd)).isCompact
  have hDiscrete : IsDiscrete S := by
    apply isDiscrete_of_locally_regular_equidimensional_zeros
      (D := D × D') (F := F) (by rw [Module.finrank_prod, hDim])
    rintro ⟨x, y⟩ (hxy : e x = j y)
    obtain ⟨c₁, c₂, c, hx, hy, hxC, hyC, hc₁i, hc₂i, hc, _, hSurj⟩ := hTrans x y hxy
    let k (z : P × Q) := (c₁ z.1, c₂ z.2)
    let U := c₁.source ×ˢ c₂.source
    have hU : U ∈ 𝓝 (x, y) := (c₁.open_source.prod c₂.open_source).mem_nhds ⟨hx, hy⟩
    have hK : InjOn k U := fun a ha b hb hh => Prod.ext
      (c₁.injOn ha.1 hb.1 (congrArg Prod.fst hh)) (c₂.injOn ha.2 hb.2 (congrArg Prod.snd hh))
    have hkC : ContinuousAt k (x, y) := ((c₁.continuousAt hx).comp continuousAt_fst).prodMk
      ((c₂.continuousAt hy).comp continuousAt_snd)
    have hci₁ := hc₁i.contMDiffAt (c₁.open_target.mem_nhds (c₁.map_source hx))
    have hci₂ := hc₂i.contMDiffAt (c₂.open_target.mem_nhds (c₂.map_source hy))
    have hc₁ := hc.contMDiffAt (c.open_source.mem_nhds hxC)
    have hc₂ := hc.contMDiffAt (c.open_source.mem_nhds hyC)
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
    have hSm : ContDiffAt ℝ ∞ (intersectionEquationInCharts e j c₁ c₂ c) (k (x, y)) :=
      (hLeft.comp (k (x, y)) contDiffAt_fst).sub (hRight.comp (k (x, y)) contDiffAt_snd)
    refine ⟨k, intersectionEquationInCharts e j c₁ c₂ c, U, hU, hK, hkC, hSm, hSurj, ?_⟩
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

/-- The same criterion with the canonical charts at each coincidence. -/
theorem finite_intersection_of_complementary_transverse_maps
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F)
    (hTrans : ∀ x y, e x = j y → Surjective
      (fderiv ℝ (localIntersectionEquation (F := F) e j x y) (chartAt D x x, chartAt D' y y))) :
    (range e ∩ range j).Finite := by
  refine finite_intersection_of_complementary_transverse_maps_in_charts e j he hj hDim
    (fun x y h => ?_)
  exact ⟨chartAt D x, chartAt D' y, chartAt F (e x), mem_chart_source D x,
    mem_chart_source D' y, mem_chart_source F (e x), h ▸ mem_chart_source F (e x),
    contMDiffOn_chart_symm (I := Model D) (x := x), contMDiffOn_chart_symm (I := Model D') (x := y),
    contMDiffOn_chart (I := Model F) (x := e x),
    contMDiffOn_chart_symm (I := Model F) (x := e x), hTrans x y h⟩

end

end Manifolds

end Uniruledness.AbelianCover
