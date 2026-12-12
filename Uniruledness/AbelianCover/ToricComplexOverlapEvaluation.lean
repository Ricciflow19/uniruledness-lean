import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions

/-!
# Evaluation of common-face regular functions in the analytic toric atlas
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev X := toricScheme ℂ
private abbrev S := Spec (CommRingCat.of ℂ)

/-- The evaluation of a maximal-chart coordinate ring at an ordinary complex point. -/
def toricComplexChartEvaluation (i : MaximalChart) (z : V) : ChartRing ℂ (chartFacets i) →+* ℂ :=
  (MvPolynomial.aeval z).toRingHom.comp (maximalChartRingEquiv ℂ i).toRingHom

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two vertex coordinates for the same complex point give a common-face
evaluation restricting to the two polynomial evaluations. -/
theorem toricComplexVertexMap_exists_overlapEvaluation (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    ∃ e : ChartRing ℂ (chartOverlap i j) →+* ℂ,
      e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z ∧
      e.comp (restrictChartRing ℂ Finset.inter_subset_right).toRingHom = toricComplexChartEvaluation j w := by
  let E := toricProjectiveEmbedding ℂ
  letI : IsClosedImmersion E := toricProjectiveEmbedding_isClosedImmersion ℂ
  let f := maximalChartInclusion ℂ i
  let g := maximalChartInclusion ℂ j
  let a := Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation i z))
  let b := Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation j w))
  have hPoint := congrArg (fun p : toricComplexPoints =>
    complexProjectiveSchemePoint ToricHomogeneousIndex p.val) h
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint] at hPoint
  change (_ ≫ E) = (_ ≫ E) at hPoint
  have hBase := (cancel_mono E).mp hPoint
  have hA (i : MaximalChart) (z : V) :
      complexAffinePoint z ≫ hBranchPolynomialChart ℂ i =
        Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation i z)) ≫ maximalChartInclusion ℂ i := by
    rw [hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  rw [hA, hA] at hBase
  have hab : a ≫ f = b ≫ g := hBase
  let L := pullback.lift a b hab
  let F := commonFacePullbackIso ℂ i j
  let y := L ≫ F.inv
  have h₁ : F.hom ≫ pullback.fst f g = faceMap ℂ Finset.inter_subset_left :=
    commonFaceToPullback_fst ℂ i j
  have h₂ : F.hom ≫ pullback.snd f g = faceMap ℂ Finset.inter_subset_right :=
    commonFaceToPullback_snd ℂ i j
  have hLeft : y ≫ faceMap ℂ Finset.inter_subset_left = a := by
    change (L ≫ F.inv) ≫ faceMap ℂ Finset.inter_subset_left = a
    rw [← h₁, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hRight : y ≫ faceMap ℂ Finset.inter_subset_right = b := by
    change (L ≫ F.inv) ≫ faceMap ℂ Finset.inter_subset_right = b
    rw [← h₂, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  let e := (Spec.preimage y).hom
  refine ⟨e, ?_, ?_⟩
  · have he := congrArg Spec.preimage hLeft
    change Spec.preimage (y ≫ Spec.map (CommRingCat.ofHom (restrictChartRing ℂ Finset.inter_subset_left).toRingHom)) =
      Spec.preimage (Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation i z))) at he
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at he
    exact congrArg CommRingCat.Hom.hom he
  · have he := congrArg Spec.preimage hRight
    change Spec.preimage (y ≫ Spec.map (CommRingCat.ofHom (restrictChartRing ℂ Finset.inter_subset_right).toRingHom)) =
      Spec.preimage (Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation j w))) at he
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at he
    exact congrArg CommRingCat.Hom.hom he

/-- The Cartier unit of the common branch line on the shared affine face. -/
def toricBranchCartierOverlapUnit (i j : MaximalChart) : (ChartRing ℂ (chartOverlap i j))ˣ :=
  divisorTransition ℂ (boundaryDivisor 5) Finset.inter_subset_left Finset.inter_subset_right

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a common analytic overlap the four branch polynomials transform
by the value of the same algebraic Cartier unit. -/
theorem toricComplexVertexMap_branchEquations_changeFrame (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    ∃ e : ChartRing ℂ (chartOverlap i j) →+* ℂ,
      e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z ∧
      ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) =
        e (toricBranchCartierOverlapUnit i j) * MvPolynomial.aeval w (hBranchPolynomialSection ℂ j b) := by
  obtain ⟨e, hl, hr⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  refine ⟨e, hl, fun b => ?_⟩
  have h₁ := DFunLike.congr_fun hl (hBranchChartSections ℂ i b)
  have h₂ := DFunLike.congr_fun hr (hBranchChartSections ℂ j b)
  have hC := congrArg e (congrFun (hBranchChartSections_overlap ℂ i j) b)
  change e ((toricBranchCartierOverlapUnit i j : ChartRing ℂ (chartOverlap i j)) *
    restrictChartRing ℂ Finset.inter_subset_right (hBranchChartSections ℂ j b)) =
      e (restrictChartRing ℂ Finset.inter_subset_left (hBranchChartSections ℂ i b)) at hC
  rw [map_mul] at hC
  exact h₁.symm.trans (hC.symm.trans (congrArg (e (toricBranchCartierOverlapUnit i j) * ·) h₂))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A common-face regular function is a holomorphic germ in the
original affine coordinates wherever the face evaluation exists. -/
theorem toricComplexVertexMap_exists_analytic_overlapFunction (i j : MaximalChart)
    (r : ChartRing ℂ (chartOverlap i j)) :
    ∃ F : V → ℂ, ∀ (z : V) (e : ChartRing ℂ (chartOverlap i j) →+* ℂ),
      e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z →
      AnalyticAt ℂ F z ∧ F z = e r := by
  let d := faceMonomial ℂ (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) (chartOverlap i j)
  let R := restrictChartRing ℂ (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
  letI := R.toRingHom.toAlgebra
  letI : IsLocalization.Away d (ChartRing ℂ (chartOverlap i j)) :=
    faceIsLocalization ℂ (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) Finset.inter_subset_left
  obtain ⟨n, a, hFrac⟩ := IsLocalization.Away.surj d r
  let f (z : V) := toricComplexChartEvaluation i z a
  let g (z : V) := toricComplexChartEvaluation i z d
  refine ⟨fun z => f z / g z ^ n, ?_⟩
  intro z e hEval
  have hA := DFunLike.congr_fun hEval a
  have hD := DFunLike.congr_fun hEval d
  change e (R a) = f z at hA
  change e (R d) = g z at hD
  have hUnit : IsUnit (R d) := IsLocalization.map_units (ChartRing ℂ (chartOverlap i j))
    (⟨d, ⟨1, pow_one d⟩⟩ : Submonoid.powers d)
  have hg₀ : g z ≠ 0 := hD ▸ (hUnit.map e).ne_zero
  have hf : AnalyticAt ℂ f z := complexPolynomial_analyticAt (maximalChartRingEquiv ℂ i a) z
  have hg : AnalyticAt ℂ g z := complexPolynomial_analyticAt (maximalChartRingEquiv ℂ i d) z
  refine ⟨hf.div (hg.pow n) (pow_ne_zero _ hg₀), (div_eq_iff (pow_ne_zero _ hg₀)).mpr ?_⟩
  change r * R d ^ n = R a at hFrac
  have hEq := congrArg e hFrac
  rw [map_mul, map_pow, hA, hD] at hEq
  exact hEq.symm

/-- The analytic function representing the branch Cartier unit on the vertex overlap. -/
def toricComplexBranchFrameChange (i j : MaximalChart) : V → ℂ :=
  (toricComplexVertexMap_exists_analytic_overlapFunction i j (toricBranchCartierOverlapUnit i j)).choose

/-- The analytic frame change agrees with evaluation of the algebraic unit. -/
theorem toricComplexBranchFrameChange_eq_evaluation (i j : MaximalChart) (z : V)
    (e : ChartRing ℂ (chartOverlap i j) →+* ℂ)
    (he : e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z) :
    AnalyticAt ℂ (toricComplexBranchFrameChange i j) z ∧
      toricComplexBranchFrameChange i j z = e (toricBranchCartierOverlapUnit i j) :=
  (toricComplexVertexMap_exists_analytic_overlapFunction i j (toricBranchCartierOverlapUnit i j)).choose_spec z e he

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic Cartier unit describes the change of all four branch equations. -/
theorem toricComplexBranchFrameChange_spec (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    AnalyticAt ℂ (toricComplexBranchFrameChange i j) z ∧ toricComplexBranchFrameChange i j z ≠ 0 ∧
      ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) =
        toricComplexBranchFrameChange i j z * MvPolynomial.aeval w (hBranchPolynomialSection ℂ j b) := by
  obtain ⟨e, he, hB⟩ := toricComplexVertexMap_branchEquations_changeFrame i j z w h
  obtain ⟨hM, hE⟩ := toricComplexBranchFrameChange_eq_evaluation i j z e he
  have hm₀ : toricComplexBranchFrameChange i j z ≠ 0 := by
    rw [hE]
    exact ((toricBranchCartierOverlapUnit i j).isUnit.map e).ne_zero
  refine ⟨hM, hm₀, ?_⟩
  intro b
  rw [hE, hB b]

/-- The four branch equations have a common, nonvanishing holomorphic
change of frame on every vertex overlap. -/
theorem toricComplexVertexMap_exists_analytic_branchFrameChange (i j : MaximalChart) :
    ∃ m : V → ℂ, ∀ z w, toricComplexVertexMap i z = toricComplexVertexMap j w →
      AnalyticAt ℂ m z ∧ m z ≠ 0 ∧
        ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) =
          m z * MvPolynomial.aeval w (hBranchPolynomialSection ℂ j b) :=
  ⟨toricComplexBranchFrameChange i j, toricComplexBranchFrameChange_spec i j⟩

end

end Uniruledness.AbelianCover
