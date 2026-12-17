import Mathlib.Analysis.Convex.Contractible
import Uniruledness.AbelianCover.LocalBranchComplementConnected
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# Surjectivity on fundamental groups from an affine toric chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev D := toricComplexBranchComplement
private abbrev a := toricComplexVertexMap

set_option backward.isDefEq.respectTransparency false in
theorem toricComplexVertexMap_mem_other_range_iff (i k : MaximalChart) (z : V) :
    a i z ∈ range (a k) ↔ z ∈ complexToricChartOverlap i k := by
  choose e _ hPoint hRange using toricComplexPoints_has_vertex_chart
  have hEq : a = e := by
    funext j w
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    apply Subtype.ext
    exact (toricComplexVertexMap_schemePoint j w).symm.trans (hPoint j w)
  rw [hEq]
  exact toricComplexPoints_vertex_chart_mem_range_iff hPoint hRange i k z

private def removedCoordinates (i k : MaximalChart) : Finset (Fin 3) :=
  Finset.univ.filter fun j => chartFacet i j ∉ chartFacets k

private theorem mem_removedCoordinates_iff (i k : MaximalChart) (j : Fin 3) :
    j ∈ removedCoordinates i k ↔ chartFacet i j ∉ chartFacets k := by
  simp [removedCoordinates]

/-- Every affine vertex chart is dense in the ordinary toric topology. -/
theorem toricComplexVertexMap_dense_range (k : MaximalChart) : Dense (range (a k)) := by
  intro q
  obtain ⟨i, z, rfl⟩ : ∃ i z, a i z = q := by
    obtain ⟨i, z, h⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q
    exact ⟨i, z, h⟩
  let P : MvPolynomial (Fin 3) ℂ := ∏ j ∈ removedCoordinates i k, MvPolynomial.X j
  have hValue (w : V) : MvPolynomial.aeval w P ≠ 0 ↔ w ∈ complexToricChartOverlap i k := by
    simp only [P, map_prod, Finset.prod_ne_zero_iff, MvPolynomial.aeval_X, mem_removedCoordinates_iff]
    rfl
  have hNonempty : {w : V | MvPolynomial.aeval w P ≠ 0}.Nonempty :=
    ⟨fun _ => 1, (hValue _).mpr (fun _ _ => one_ne_zero)⟩
  have hZ : z ∈ closure {w : V | MvPolynomial.aeval w P ≠ 0} :=
    complexPolynomial_nonvanishing_dense P hNonempty z
  apply map_mem_closure (toricComplexVertexMap_openEmbedding i).continuous hZ
  intro w hw
  exact (toricComplexVertexMap_mem_other_range_iff i k w).mpr ((hValue w).mp hw)

/-- The part of the branch complement in a chosen vertex chart. -/
def toricBranchComplementInChart (k : MaximalChart) : Set D :=
  (Subtype.val : D → toricComplexPoints) ⁻¹' range (a k)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem branchComplement_has_neighborhood_for_chart (k : MaximalChart) (q : D) :
    ∃ U : Set D, IsOpen U ∧ q ∈ U ∧ IsSimplyConnected U ∧
      IsPathConnected (toricBranchComplementInChart k ∩ U) := by
  classical
  obtain ⟨i, z, hz⟩ : ∃ i z, a i z = q.val := by
    obtain ⟨i, z, h⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
    exact ⟨i, z, h⟩
  let hA := toricComplexVertexMap_openEmbedding i
  let B := (removedCoordinates i k).filter fun j => z j = 0
  have hCenter (j : Fin 3) (hj : j ∈ B) : z j = 0 := (Finset.mem_filter.mp hj).2
  have hOff : ∀ᶠ w in 𝓝 z, ∀ j : Fin 3, j ∈ removedCoordinates i k → j ∉ B → w j ≠ 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ removedCoordinates i k ∧ j ∉ B
    · have hNZ : z j ≠ 0 := fun hn => hj.2 (Finset.mem_filter.mpr ⟨hj.1, hn⟩)
      exact ((isOpen_ne_fun (continuous_apply j) continuous_const).eventually_mem hNZ).mono
        fun _ hw _ _ => hw
    · exact Eventually.of_forall fun _ h₁ h₂ => (hj ⟨h₁, h₂⟩).elim
  have hzD : a i z ∈ D := by rw [hz]; exact q.property
  have hD : ∀ᶠ w in 𝓝 z, a i w ∈ D :=
    hA.continuous.continuousAt.eventually
      (toricComplexBranchComplement_isOpen_isPathConnected.1.eventually_mem hzD)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff_ball.mp (hD.and hOff)
  let W := Metric.ball z r
  let K : Set V := {w | ∀ j ∈ B, w j ≠ 0}
  let U : Set D := (Subtype.val : D → toricComplexPoints) ⁻¹' (a i '' W)
  have hChart (w : V) (hw : w ∈ W) : a i w ∈ range (a k) ↔ w ∈ K := by
    rw [toricComplexVertexMap_mem_other_range_iff]
    constructor
    · intro h j hj
      exact h j ((mem_removedCoordinates_iff i k j).mp (Finset.mem_filter.mp hj).1)
    · intro h j hj
      by_cases hJ : j ∈ B
      · exact h j hJ
      · exact (hR w hw).2 j ((mem_removedCoordinates_iff i k j).mpr hj) hJ
  let e : W → D := fun w => ⟨a i w.val, (hR w.val w.property).1⟩
  have he : IsEmbedding e := IsEmbedding.of_comp
    ((hA.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hA.isEmbedding.comp IsEmbedding.subtypeVal)
  have hURange : U = range e := by
    ext u
    constructor
    · rintro ⟨w, hw, hwu⟩
      exact ⟨⟨w, hw⟩, Subtype.ext hwu⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
  have hUSimply : IsSimplyConnected U := by
    letI : ContractibleSpace W := (convex_ball z r).contractibleSpace ⟨z, Metric.mem_ball_self hr⟩
    rw [hURange, ← image_univ]
    exact he.isSimplyConnected_image.mpr
      ((Homeomorph.Set.univ W).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance)
  have hOpen : IsOpen U := (hA.isOpenMap _ Metric.isOpen_ball).preimage continuous_subtype_val
  have hPath : IsPathConnected (toricBranchComplementInChart k ∩ U) := by
    have hImage : (Subtype.val : D → toricComplexPoints) '' (toricBranchComplementInChart k ∩ U) =
        a i '' (W ∩ K) := by
      ext y
      constructor
      · rintro ⟨u, ⟨hu, w, hw, hwu⟩, rfl⟩
        exact ⟨w, ⟨hw, (hChart w hw).mp (hwu.symm ▸ hu)⟩, hwu⟩
      · rintro ⟨w, ⟨hw, hK⟩, rfl⟩
        exact ⟨e ⟨w, hw⟩, ⟨(hChart w hw).mpr hK, w, hw, rfl⟩, rfl⟩
    rw [IsInducing.subtypeVal.isPathConnected_iff, hImage]
    exact (complexBall_avoiding_coordinateHyperplanes_isPathConnected B z hr hCenter).image hA.continuous
  exact ⟨U, hOpen, ⟨z, Metric.mem_ball_self hr, hz⟩, hUSimply, hPath⟩

/-- The inclusion from the branch complement in any vertex chart is
surjective on the fundamental group of the global branch complement. -/
theorem toricBranchComplementInChart_fundamentalGroup_surjective (k : MaximalChart)
    (o : toricBranchComplementInChart k) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(toricBranchComplementInChart k, D)) o) := by
  letI := toricComplexAnalyticChartedSpace
  letI : LocallyPathConnectedSpace toricComplexPoints :=
    ChartedSpace.locallyPathConnectedSpace (H := V) (M := toricComplexPoints)
  have hOpenD := toricComplexBranchComplement_isOpen_isPathConnected.1
  letI : LocallyPathConnectedSpace D := hOpenD.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hDense : Dense (toricBranchComplementInChart k) :=
    (toricComplexVertexMap_dense_range k).preimage hOpenD.isOpenEmbedding_subtypeVal.isOpenMap
  choose U hO hQ hS hP using branchComplement_has_neighborhood_for_chart k
  intro p
  obtain ⟨q, hq⟩ := pathQuotient_map_surjective_of_dense_chartCover _ hDense U hO
    (fun x => ⟨x, hQ x⟩) hS hP (FundamentalGroup.toPath p)
  exact ⟨FundamentalGroup.fromPath q, congrArg FundamentalGroup.fromPath hq⟩

end

end Uniruledness.AbelianCover
