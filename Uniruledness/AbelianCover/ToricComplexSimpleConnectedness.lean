import Mathlib.Analysis.Convex.Contractible
import Uniruledness.AbelianCover.SimplyConnectedChartCover
import Uniruledness.AbelianCover.ToricComplexChartOverlaps
import Uniruledness.AbelianCover.ToricProjectiveAffineCharts
import Uniruledness.AppendixA.AffinePolynomialComplexEmbedding
import Uniruledness.AppendixA.ClosedProjectiveComplexPoints

/-!
# Simple connectedness of the actual complex toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance complexToricMaximalChartOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i

private abbrev I := ToricHomogeneousIndex
private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev V := Fin 3 → ℂ
private abbrev p := toricProjectiveEmbedding ℂ
private abbrev Y := polynomialProjectiveSpace I ℂ
private abbrev P := ℙ ℂ (I → ℂ)
private abbrev S := toricScheme ℂ
private abbrev j (i : MaximalChart) := hBranchPolynomialChart ℂ i
private abbrev v (i : MaximalChart) := projectiveCoordinateInclusion ℂ (Sum.inl i : I)
private abbrev c (i : MaximalChart) := complexProjectiveCoordinateMap (Sum.inl i : I)
private abbrev s : C := IsLocalRing.closedPoint ℂ

/-- Complex points of the actual toric base with the topology induced
by its closed projective embedding. -/
abbrev toricComplexPoints := projectiveComplexPointImage I p

set_option backward.isDefEq.respectTransparency false in
private theorem mem_complex_vertex_chart_iff (i : MaximalChart) (q : P) :
    q ∈ range (c i) ↔ complexProjectiveSchemePoint I q s ∈ (v i).opensRange := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [complexProjectiveSchemePoint_coordinate, Scheme.Hom.comp_apply]
    exact ⟨complexAffinePoint z s, rfl⟩
  · intro h
    have hRep : q.rep (Sum.inl i) ≠ 0 := by
      unfold complexProjectiveSchemePoint at h
      exact (polynomialProjectivePoint_mem_coordinateRange_iff ℂ q.rep _ (Sum.inl i) s).mp h
    exact complexProjectiveCoordinateMap_exists_of_rep_ne_zero q (Sum.inl i) hRep

private theorem complex_projective_point_over_ground (q : P) :
    complexProjectiveSchemePoint I q ≫ polynomialProjectiveStructureMap I ℂ = 𝟙 C := by
  unfold complexProjectiveSchemePoint
  rw [polynomialProjectivePoint_comp_structureMap]
  simp

private theorem complex_toric_lift_over_ground {q : P} {x : C ⟶ S}
    (h : x ≫ p = complexProjectiveSchemePoint I q) : x ≫ toricStructureMap ℂ = 𝟙 C := by
  rw [← toricProjectiveEmbedding_comp_structureMap ℂ, ← Category.assoc, h]
  exact complex_projective_point_over_ground q

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toric_lift_to_polynomialChart (i : MaximalChart) (x : C ⟶ S)
    (hGround : x ≫ toricStructureMap ℂ = 𝟙 C) (hPoint : x s ∈ (j i).opensRange) :
    ∃ z : V, complexAffinePoint z ≫ j i = x := by
  have hRange : range x ⊆ range (j i) := by
    rintro _ ⟨t, rfl⟩
    have ht : t = s := Subsingleton.elim _ _
    rwa [ht]
  let e := IsOpenImmersion.lift (j i) x hRange
  have hE : e ≫ j i = x := IsOpenImmersion.lift_fac _ _ _
  have hB : e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 3) ℂ))) = 𝟙 C := by
    rw [← hBranchPolynomialChart_comp, ← Category.assoc, hE, hGround]
  obtain ⟨z, hz⟩ := exists_complexAffinePoint_eq e hB
  exact ⟨z, by rw [hz, hE]⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricComplexPoints_has_vertex_polynomial_chart (i : MaximalChart) :
    let J := {j : I // j ≠ (Sum.inl i : I)}
    ∃ (e : V → toricComplexPoints) (F : J → MvPolynomial (Fin 3) ℂ) (G : Fin 3 → MvPolynomial J ℂ),
      IsOpenEmbedding e ∧
      (∀ z, (complexAffinePoint z ≫ j i) ≫ p = complexProjectiveSchemePoint I (e z).val) ∧
      range e = Subtype.val ⁻¹' range (c i) ∧
      (∀ z, (e z).val = c i (fun k => MvPolynomial.aeval z (F k))) ∧
      Function.LeftInverse (fun (y : J → ℂ) (k : Fin 3) => MvPolynomial.aeval y (G k))
        (fun (z : V) (k : J) => MvPolynomial.aeval z (F k)) := by
  obtain ⟨f, hF, hComp, hGround⟩ := toricProjectiveEmbedding_has_affinePolynomialChart i
  letI : IsClosedImmersion f := hF
  obtain ⟨F, G, ha, hInv, hA⟩ := closedImmersion_affinePolynomialComplex_embedding_with_inverse f hGround
  let a (z : V) (k : {j : I // j ≠ (Sum.inl i : I)}) := MvPolynomial.aeval z (F k)
  have hPoint (z : V) : (complexAffinePoint z ≫ j i) ≫ p = complexProjectiveSchemePoint I (c i (a z)) := by
    rw [Category.assoc, ← hComp, ← Category.assoc, hA, complexProjectiveSchemePoint_coordinate]
  let e (z : V) : toricComplexPoints := ⟨c i (a z), complexAffinePoint z ≫ j i, hPoint z⟩
  have hE : IsEmbedding e := by
    have h := (complexProjectiveCoordinateMap_isOpenEmbedding (Sum.inl i : I)).isEmbedding.comp ha
    exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h
  have hRange : range e = Subtype.val ⁻¹' range (c i) := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨a z, rfl⟩
    · intro hq
      obtain ⟨y, hy⟩ := hq
      obtain ⟨x, hx⟩ := q.property
      have hS : x ≫ p = complexAffinePoint y ≫ v i := by
        rw [hx, ← hy, complexProjectiveSchemePoint_coordinate]
      have hR : p (x s) ∈ (v i).opensRange := by
        have h := congrArg (fun f : C ⟶ Y => f s) hS
        change p (x s) = v i (complexAffinePoint y s) at h
        exact ⟨complexAffinePoint y s, h.symm⟩
      have hPre : x s ∈ (maximalChartInclusion ℂ i).opensRange := by
        rw [← toricProjectiveEmbedding_preimage_vertex]
        exact hR
      let u := Scheme.Spec.mapIso (maximalChartRingEquiv ℂ i).toRingEquiv.toCommRingCatIso.op
      obtain ⟨w, hw⟩ := hPre
      have hL : x s ∈ (j i).opensRange := by
        refine ⟨u.inv w, ?_⟩
        change maximalChartInclusion ℂ i (u.hom (u.inv w)) = x s
        have h := congrArg (fun f : faceScheme ℂ (chartFacets i) ⟶
          faceScheme ℂ (chartFacets i) => f w) u.inv_hom_id
        exact (congrArg (maximalChartInclusion ℂ i) h).trans hw
      obtain ⟨z, hz⟩ := toric_lift_to_polynomialChart i x (complex_toric_lift_over_ground hx) hL
      refine ⟨z, Subtype.ext ?_⟩
      have hProj : complexProjectiveSchemePoint I (c i (a z)) =
          complexProjectiveSchemePoint I (c i y) := by
        rw [← hPoint z, hz, hS, complexProjectiveSchemePoint_coordinate]
      rw [complexProjectiveSchemePoint_coordinate, complexProjectiveSchemePoint_coordinate] at hProj
      have hAff := (cancel_mono (v i)).mp hProj
      unfold complexAffinePoint at hAff
      have hCoords : a z = y := by
        funext k
        have hAlg := Spec.map_injective hAff
        have hAt := ConcreteCategory.congr_hom hAlg (MvPolynomial.X k)
        change MvPolynomial.aeval (a z) (MvPolynomial.X k) = MvPolynomial.aeval y (MvPolynomial.X k) at hAt
        simpa only [MvPolynomial.aeval_X] using hAt
      exact (congrArg (c i) hCoords).trans hy
  refine ⟨e, F, G, ⟨hE, ?_⟩, hPoint, hRange, fun _ => rfl, hInv⟩
  rw [hRange]
  exact (complexProjectiveCoordinateMap_isOpenEmbedding (Sum.inl i : I)).isOpen_range.preimage
    continuous_subtype_val

theorem toricComplexPoints_has_vertex_chart (i : MaximalChart) :
    ∃ e : V → toricComplexPoints, IsOpenEmbedding e ∧
      (∀ z, (complexAffinePoint z ≫ j i) ≫ p = complexProjectiveSchemePoint I (e z).val) ∧
      range e = Subtype.val ⁻¹' range (c i) := by
  obtain ⟨e, _, _, he, hPoint, hRange, _, _⟩ := toricComplexPoints_has_vertex_polynomial_chart i
  exact ⟨e, he, hPoint, hRange⟩

private theorem toricComplexPoint_evaluation (z : V) :
    complexAffinePoint z s = affineFieldPoint (MvPolynomial.aeval (R := ℂ) z).toRingHom := by
  have hs : s = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary toric points lie in the ambient projective vertex charts. -/
theorem toricComplexPoints_exists_mem_vertex_chart (q : toricComplexPoints) :
    ∃ i : MaximalChart, q.val ∈ range (c i) := by
  obtain ⟨x, hx⟩ := q.property
  obtain ⟨i, w, hw⟩ := (maximalChartCover ℂ).exists_eq (x s)
  refine ⟨i, ?_⟩
  apply (mem_complex_vertex_chart_iff i q.val).mpr
  rw [← hx]
  change x s ∈ p ⁻¹ᵁ (v i).opensRange
  exact (congrArg (fun U : (toricScheme ℂ).Opens => x s ∈ U)
    (toricProjectiveEmbedding_preimage_vertex i)).mpr ⟨w, hw⟩

set_option backward.isDefEq.respectTransparency false in
/-- The overlap of two vertex charts omits the coordinates corresponding
to the rays missing from the second chart. -/
theorem toricComplexPoints_vertex_chart_mem_range_iff
    {e : MaximalChart → V → toricComplexPoints}
    (hPoints : ∀ i z, (complexAffinePoint z ≫ j i) ≫ p = complexProjectiveSchemePoint I (e i z).val)
    (hR : ∀ i, range (e i) = Subtype.val ⁻¹' range (c i)) (i k : MaximalChart) (z : V) :
    e i z ∈ range (e k) ↔ z ∈ complexToricChartOverlap i k := by
  rw [hR k]
  change (e i z).val ∈ range (c k) ↔ _
  rw [mem_complex_vertex_chart_iff, ← hPoints, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  change j i (complexAffinePoint z s) ∈ p ⁻¹ᵁ (v k).opensRange ↔ _
  rw [toricProjectiveEmbedding_preimage_vertex, toricComplexPoint_evaluation]
  have h := hBranchPolynomialChart_evaluation_mem_otherChart_iff i k z
  rwa [hBranchPolynomialChart_range] at h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex toric base of the branched covering is simply
connected in its ordinary projective topology. -/
theorem toricComplexPoints_simplyConnected : SimplyConnectedSpace toricComplexPoints := by
  classical
  choose e hE hPoints hR using toricComplexPoints_has_vertex_chart
  let U (i : MaximalChart) := range (e i)
  have hAt (i k : MaximalChart) (z : V) : e i z ∈ U k ↔ z ∈ complexToricChartOverlap i k :=
    toricComplexPoints_vertex_chart_mem_range_iff hPoints hR i k z
  have hCover (q : toricComplexPoints) : ∃ i, q ∈ U i := by
    obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart q
    exact ⟨i, (congrArg (fun U => q ∈ U) (hR i)).mpr hi⟩
  let o := e 0 (fun _ => 1)
  have hO (i : MaximalChart) : o ∈ U i := (hAt 0 i _).mpr (fun _ _ => one_ne_zero)
  have hSimply (i : MaximalChart) : IsSimplyConnected (U i) := by
    change IsSimplyConnected (range (e i))
    rw [← image_univ]
    apply (hE i).isEmbedding.isSimplyConnected_image.mpr
    exact (Homeomorph.Set.univ V).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have hOverlap (i j : MaximalChart) : IsPathConnected (U i ∩ U j) := by
    have heq : U i ∩ U j = e i '' complexToricChartOverlap i j := by
      ext q
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        exact ⟨z, (hAt i j z).mp hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_range_self z, (hAt i j z).mpr hz⟩
    rw [heq]
    exact (complexToricChartOverlap_isPathConnected i j).image (hE i).continuous
  exact simplyConnectedSpace_of_commonPoint_chartCover U (fun i => (hE i).isOpen_range)
    hCover hSimply hOverlap o hO

end

end Uniruledness.AbelianCover
