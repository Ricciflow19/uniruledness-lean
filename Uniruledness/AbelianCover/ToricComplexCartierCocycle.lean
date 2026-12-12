import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation
import Uniruledness.AppendixA.ToricFaceIntersections

/-!
# Evaluation of toric Cartier cocycles on analytic overlaps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev S := Spec (CommRingCat.of ℂ)

private def toricVertexAffineMorphism (i : MaximalChart) (z : V) : S ⟶ faceScheme ℂ (chartFacets i) :=
  Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation i z))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricVertexAffineMorphism_comp_eq (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricVertexAffineMorphism i z ≫ maximalChartInclusion ℂ i =
      toricVertexAffineMorphism j w ≫ maximalChartInclusion ℂ j := by
  let E := toricProjectiveEmbedding ℂ
  letI : IsClosedImmersion E := toricProjectiveEmbedding_isClosedImmersion ℂ
  have hPoint := congrArg (fun q : toricComplexPoints =>
    complexProjectiveSchemePoint ToricHomogeneousIndex q.val) h
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint] at hPoint
  change (_ ≫ E) = (_ ≫ E) at hPoint
  have hb := (cancel_mono E).mp hPoint
  have hEval (i : MaximalChart) (z : V) :
      complexAffinePoint z ≫ hBranchPolynomialChart ℂ i =
        toricVertexAffineMorphism i z ≫ maximalChartInclusion ℂ i := by
    rw [hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  rwa [hEval i z, hEval j w] at hb

private abbrev vertexTripleFace (i j k : MaximalChart) :=
  fanFaceIntersection (fanFaceIntersection (maximalFace i) (maximalFace j)) (maximalFace k)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex point common to three vertex charts can be evaluated
on their common affine face, compatibly with all three charts. -/
theorem toricComplexVertexMap_exists_tripleOverlapEvaluation (i j k : MaximalChart) (z w t : V)
    (hij : toricComplexVertexMap i z = toricComplexVertexMap j w)
    (hik : toricComplexVertexMap i z = toricComplexVertexMap k t) :
    let F := vertexTripleFace i j k
    let hi : F.val ⊆ chartFacets i := Finset.inter_subset_left.trans Finset.inter_subset_left
    let hj : F.val ⊆ chartFacets j := Finset.inter_subset_left.trans Finset.inter_subset_right
    let hk : F.val ⊆ chartFacets k := Finset.inter_subset_right
    ∃ e : ChartRing ℂ F.val →+* ℂ,
      e.comp (restrictChartRing ℂ hi).toRingHom = toricComplexChartEvaluation i z ∧
      e.comp (restrictChartRing ℂ hj).toRingHom = toricComplexChartEvaluation j w ∧
      e.comp (restrictChartRing ℂ hk).toRingHom = toricComplexChartEvaluation k t := by
  let F := vertexTripleFace i j k
  let I := maximalFace i
  let J := maximalFace j
  let K := maximalFace k
  let f := toricFaceInclusion ℂ F
  let a := toricVertexAffineMorphism i z ≫ maximalChartInclusion ℂ i
  letI : IsOpenImmersion f := toricFaceInclusion_isOpenImmersion ℂ F
  letI : IsOpenImmersion (toricFaceInclusion ℂ I) := toricFaceInclusion_isOpenImmersion ℂ I
  letI : IsOpenImmersion (toricFaceInclusion ℂ J) := toricFaceInclusion_isOpenImmersion ℂ J
  letI : IsOpenImmersion (toricFaceInclusion ℂ K) := toricFaceInclusion_isOpenImmersion ℂ K
  letI : IsOpenImmersion (maximalChartInclusion ℂ j) := maximalChartInclusion_isOpenImmersion ℂ j
  letI : IsOpenImmersion (maximalChartInclusion ℂ k) := maximalChartInclusion_isOpenImmersion ℂ k
  have hIJ := toricVertexAffineMorphism_comp_eq i j z w hij
  have hIK := toricVertexAffineMorphism_comp_eq i k z t hik
  have hF : f.opensRange = ((toricFaceInclusion ℂ I).opensRange ⊓ (toricFaceInclusion ℂ J).opensRange) ⊓
      (toricFaceInclusion ℂ K).opensRange := by
    change (toricFaceInclusion ℂ (fanFaceIntersection (fanFaceIntersection I J) K)).opensRange = _
    rw [toricFaceInclusion_opensRange_intersection, toricFaceInclusion_opensRange_intersection]
  have hRange : range a ⊆ range f := by
    rintro _ ⟨p, rfl⟩
    change a p ∈ f.opensRange
    rw [hF]
    refine ⟨⟨⟨toricVertexAffineMorphism i z p, rfl⟩, ?_⟩, ?_⟩
    · change (toricVertexAffineMorphism i z ≫ maximalChartInclusion ℂ i) p ∈
        (maximalChartInclusion ℂ j).opensRange
      rw [hIJ]
      exact ⟨toricVertexAffineMorphism j w p, rfl⟩
    · change (toricVertexAffineMorphism i z ≫ maximalChartInclusion ℂ i) p ∈
        (maximalChartInclusion ℂ k).opensRange
      rw [hIK]
      exact ⟨toricVertexAffineMorphism k t p, rfl⟩
  let l := IsOpenImmersion.lift f a hRange
  have hl : l ≫ f = a := IsOpenImmersion.lift_fac f a hRange
  have hEval (m : MaximalChart) (p : V) (hm : F.val ⊆ chartFacets m)
      (h : a = toricVertexAffineMorphism m p ≫ maximalChartInclusion ℂ m) :
      (Spec.preimage l).hom.comp (restrictChartRing ℂ hm).toRingHom = toricComplexChartEvaluation m p := by
    let g := maximalChartInclusion ℂ m
    letI : IsOpenImmersion g := maximalChartInclusion_isOpenImmersion ℂ m
    have hL : l ≫ faceMap ℂ hm = toricVertexAffineMorphism m p := by
      apply (cancel_mono g).mp
      rw [Category.assoc, faceMap_comp_maximalChartInclusion, hl, h]
    have hh := congrArg Spec.preimage hL
    change Spec.preimage (l ≫ Spec.map (CommRingCat.ofHom (restrictChartRing ℂ hm).toRingHom)) =
      Spec.preimage (Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation m p))) at hh
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at hh
    exact congrArg CommRingCat.Hom.hom hh
  exact ⟨(Spec.preimage l).hom, hEval i z _ rfl, hEval j w _ hIJ, hEval k t _ hIK⟩

/-- The inverse Cartier unit represented as a function in the source
vertex coordinates, in the Hermitian density convention. -/
def toricComplexDivisorFrameChange (d : InvariantDivisor) (i j : MaximalChart) (z : V) : ℂ :=
  ((toricComplexVertexMap_exists_analytic_overlapFunction i j ((divisorUnitCocycle ℂ d).unit i j)).choose z)⁻¹

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic frame change is the inverse of the evaluated unit. -/
theorem toricComplexDivisorFrameChange_eq_evaluation (d : InvariantDivisor) (i j : MaximalChart) (z : V)
    (e : ChartRing ℂ (chartOverlap i j) →+* ℂ)
    (he : e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z) :
    AnalyticAt ℂ (toricComplexDivisorFrameChange d i j) z ∧
      toricComplexDivisorFrameChange d i j z = (e ((divisorUnitCocycle ℂ d).unit i j))⁻¹ := by
  let g := (divisorUnitCocycle ℂ d).unit i j
  obtain ⟨hA, hE⟩ := (toricComplexVertexMap_exists_analytic_overlapFunction i j g).choose_spec z e he
  have h₀ : e g ≠ 0 := (g.isUnit.map e).ne_zero
  exact ⟨hA.inv (hE.symm ▸ h₀), congrArg Inv.inv hE⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the algebraic Cartier cocycle gives a holomorphic
line cocycle on triple overlaps of the analytic atlas. -/
theorem toricComplexDivisorFrameChange_cocycle (d : InvariantDivisor) (i j k : MaximalChart)
    (z w t : V) (hij : toricComplexVertexMap i z = toricComplexVertexMap j w)
    (hik : toricComplexVertexMap i z = toricComplexVertexMap k t) :
    toricComplexDivisorFrameChange d i k z =
      toricComplexDivisorFrameChange d j k w * toricComplexDivisorFrameChange d i j z := by
  let F := vertexTripleFace i j k
  let hi : F.val ⊆ chartFacets i := Finset.inter_subset_left.trans Finset.inter_subset_left
  let hj : F.val ⊆ chartFacets j := Finset.inter_subset_left.trans Finset.inter_subset_right
  let hk : F.val ⊆ chartFacets k := Finset.inter_subset_right
  obtain ⟨e, heI, heJ, _⟩ := toricComplexVertexMap_exists_tripleOverlapEvaluation i j k z w t hij hik
  let E {a b : MaximalChart} (ha : F.val ⊆ chartFacets a) (hb : F.val ⊆ chartFacets b) :=
    e.comp (restrictChartRing ℂ (Finset.subset_inter ha hb)).toRingHom
  have hRes {a b : MaximalChart} (v : V) (ha : F.val ⊆ chartFacets a) (hb : F.val ⊆ chartFacets b)
      (h : e.comp (restrictChartRing ℂ ha).toRingHom = toricComplexChartEvaluation a v) :
      (E ha hb).comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation a v := by
    unfold E
    rw [RingHom.comp_assoc]
    change e.comp (((restrictChartRing ℂ (Finset.subset_inter ha hb)).comp
      (restrictChartRing ℂ Finset.inter_subset_left)).toRingHom) = _
    rw [← restrictChartRing_comp]
    exact h
  have hI := (toricComplexDivisorFrameChange_eq_evaluation d i j z (E hi hj) (hRes z hi hj heI)).2
  have hJ := (toricComplexDivisorFrameChange_eq_evaluation d j k w (E hj hk) (hRes w hj hk heJ)).2
  have hK := (toricComplexDivisorFrameChange_eq_evaluation d i k z (E hi hk) (hRes z hi hk heI)).2
  have hAlg := congrArg (fun v : (ChartRing ℂ F.val)ˣ => e v) ((divisorUnitCocycle ℂ d).cocycle i j k hi hj hk)
  change e ((restrictChartRing ℂ (Finset.subset_inter hi hj)) ((divisorUnitCocycle ℂ d).unit i j) *
    (restrictChartRing ℂ (Finset.subset_inter hj hk)) ((divisorUnitCocycle ℂ d).unit j k)) =
      e ((restrictChartRing ℂ (Finset.subset_inter hi hk)) ((divisorUnitCocycle ℂ d).unit i k)) at hAlg
  rw [map_mul] at hAlg
  rw [hI, hJ, hK, ← mul_inv_rev]
  exact congrArg Inv.inv hAlg.symm

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluated Cartier transitions multiply when the invariant
divisors are added. -/
theorem toricComplexDivisorFrameChange_add (d d' : InvariantDivisor) (i j : MaximalChart)
    (z w : V) (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexDivisorFrameChange (d + d') i j z =
      toricComplexDivisorFrameChange d i j z * toricComplexDivisorFrameChange d' i j z := by
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  rw [(toricComplexDivisorFrameChange_eq_evaluation (d + d') i j z e he).2,
    (toricComplexDivisorFrameChange_eq_evaluation d i j z e he).2,
    (toricComplexDivisorFrameChange_eq_evaluation d' i j z e he).2]
  simp only [divisorUnitCocycle, divisorTransition_add, Units.val_mul, map_mul, mul_inv_rev]
  exact mul_comm _ _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A principal toric divisor has unit transition in the chosen Cartier frames. -/
theorem toricComplexDivisorFrameChange_principal (m : Character) (i j : MaximalChart)
    (z w : V) (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexDivisorFrameChange (principalCharacterCoefficients m) i j z = 1 := by
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  rw [(toricComplexDivisorFrameChange_eq_evaluation (principalCharacterCoefficients m) i j z e he).2]
  simp [divisorUnitCocycle, divisorTransition_principal]

end

end Uniruledness.AbelianCover
