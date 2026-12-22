import Mathlib.Topology.Connected.Clopen
import Uniruledness.AbelianCover.ExplicitBranchTripleComplexPoint
import Uniruledness.AbelianCover.NormalizationComplexChartedSpace

/-!
# Path connectedness from a totally ramified complex fiber
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA

noncomputable section

local instance pathConnectedToricIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance pathConnectedToricCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private theorem pathConnectedSpace_of_singleton_fiber
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] [PreconnectedSpace Y]
    (f : X → Y) (hOpen : IsOpenMap f) (hClosed : IsClosedMap f) (x₀ : X)
    (hFiber : ∀ x, f x = f x₀ → x = x₀) : PathConnectedSpace X := by
  apply pathConnectedSpace_iff_eq.mpr
  refine ⟨x₀, eq_univ_of_forall fun x => ?_⟩
  have hImage : IsClopen (f '' pathComponent x) :=
    ⟨hClosed _ (IsClosed.pathComponent x), hOpen _ (IsOpen.pathComponent x)⟩
  have hAll : f '' pathComponent x = univ :=
    hImage.eq_univ ⟨f x, x, mem_pathComponent_self x, rfl⟩
  obtain ⟨z, hz, hz₀⟩ : f x₀ ∈ f '' pathComponent x := hAll.symm ▸ mem_univ _
  exact mem_pathComponent_of_mem (hFiber z hz₀ ▸ hz)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Three simultaneous branch equations force all three ramified
coordinates to be zero, so at least one complex fiber is a singleton. -/
theorem normalizationComplexProjection_exists_singleton_fiber :
    ∃ y : toricComplexPoints, ∃! q : normalizationComplexPoints,
      normalizationComplexProjection q = y := by
  obtain ⟨z, hTriple⟩ := hBranchPolynomialSections_exists_triple_complexZero
  obtain ⟨a, ha, hA, _⟩ := toricComplexPoints_has_vertex_chart (0 : MaximalChart)
  let v := complexAffineEvaluationPrime z
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood ℂ 0 v hBranchComplexCubeRoot_primitive
  letI := C.chartOpenImmersion
  letI := C.ground
  change hBranchPolynomialChart ℂ 0 v ∈ C.chart ''ᵁ ⊤ at hC
  rw [C.chart.image_top_eq_opensRange] at hC
  obtain ⟨w, hw⟩ := hC
  have hz : z ∈ C.complexBaseDomain := by
    refine ⟨w, ?_⟩
    change (Spec.map C.polyRestriction) w = v
    apply (hBranchPolynomialChart ℂ 0).isOpenEmbedding.injective
    change (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ 0) w = _
    rw [C.polyRestriction_comp]
    exact hw
  obtain ⟨E, hE, hProj, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart a ha hA
  obtain ⟨q₀, hq₀⟩ := normalizationComplexProjection_surjective (a z)
  have hRepresent (q : normalizationComplexPoints) (hq : normalizationComplexProjection q = a z) :
      ∃ t : C.complexPolynomialSolutions, E t = q ∧ t.val.1 = z := by
    have hMem : q ∈ range E := by
      rw [hRange]
      exact ⟨z, hz, hq.symm⟩
    obtain ⟨t, ht⟩ := hMem
    exact ⟨t, ht, ha.injective ((hProj t).symm.trans ((congrArg normalizationComplexProjection ht).trans hq))⟩
  have hZero (t : C.complexPolynomialSolutions) (ht : t.val.1 = z) : t.val.2 = 0 := by
    have hD := t.property.2.1
    change MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ 0 (C.perm 3)) ≠ 0 at hD
    rw [ht] at hD
    have hLast : C.perm 3 = 3 := by
      by_contra h
      exact hD ((hTriple _).mpr h)
    funext j
    have hj : C.perm j.castSucc ≠ 3 :=
      fun h => Fin.castSucc_ne_last j (C.perm.injective (h.trans hLast.symm))
    have hEq := t.property.2.2 j
    change t.val.2 j ^ 3 = MvPolynomial.aeval t.val.1
        (hBranchPolynomialSection ℂ 0 (C.perm j.castSucc)) /
      MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ 0 (C.perm 3)) at hEq
    rw [ht, (hTriple _).mpr hj, zero_div] at hEq
    by_contra h
    exact (pow_ne_zero 3 h) hEq
  refine ⟨a z, q₀, hq₀, fun q hq => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hRepresent q hq
  obtain ⟨u, hu, hu'⟩ := hRepresent q₀ hq₀
  have hEq : t = u := Subtype.ext (Prod.ext (ht'.trans hu'.symm) ((hZero t ht').trans (hZero u hu').symm))
  exact ht.symm.trans ((congrArg E hEq).trans hu)

/-- The ordinary complex topology on the normalization is path connected. -/
theorem normalizationComplexPoints_pathConnected : PathConnectedSpace normalizationComplexPoints := by
  letI : LocallyPathConnectedSpace normalizationComplexPoints := normalizationComplexPoints_locallyPathConnectedSpace
  letI : SimplyConnectedSpace toricComplexPoints := toricComplexPoints_simplyConnected
  obtain ⟨_, q, hq, hf⟩ := normalizationComplexProjection_exists_singleton_fiber
  exact pathConnectedSpace_of_singleton_fiber normalizationComplexProjection
    normalizationComplexProjection_isOpenMap normalizationComplexProjection_isClosedMap q
    (fun x hx => hf x (hx.trans hq))

end

end Uniruledness.AbelianCover
