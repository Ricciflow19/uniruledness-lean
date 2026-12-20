import Uniruledness.AbelianCover.ToricFixedRealManifold
import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation

/-!
# The real torus sign involution corresponding to the first lattice direction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped BigOperators Topology ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev U := Fin 3 → ℝ
private abbrev Y := toricComplexPoints
private abbrev R := toricRealPoints

/-- The sign character of the torus element with first coordinate minus one. -/
def toricVertexSignExponent (i : MaximalChart) (k : Fin 3) : ℤ := dualCharacter i k 0

/-- The resulting real affine chart transformation. -/
def toricRealVertexSignMap (i : MaximalChart) (z : U) : U :=
  fun k => (-1 : ℝ) ^ toricVertexSignExponent i k * z k

private def complexVertexSignMap (i : MaximalChart) (z : V) : V :=
  fun k => (-1 : ℂ) ^ toricVertexSignExponent i k * z k

private theorem realToComplex_signMap (i : MaximalChart) (z : U) :
    realToricCoordinateInclusion (toricRealVertexSignMap i z) = complexVertexSignMap i (realToricCoordinateInclusion z) := by
  funext k
  simp [toricRealVertexSignMap, complexVertexSignMap]

private theorem signMap_involutive (i : MaximalChart) (z : U) :
    toricRealVertexSignMap i (toricRealVertexSignMap i z) = z := by
  funext k
  change (-1 : ℝ) ^ toricVertexSignExponent i k * ((-1 : ℝ) ^ toricVertexSignExponent i k * z k) = z k
  rw [← mul_assoc, ← pow_two, ← zpow_natCast, ← zpow_mul, mul_comm (toricVertexSignExponent i k), zpow_mul]
  norm_num

private def signMonomialEvaluation {s : Finset (Fin 6)} (e : ChartRing ℂ s →+* ℂ) :
    Multiplicative (characterMonoid s) →* ℂ where
  toFun m := (-1 : ℂ) ^ m.toAdd.val 0 * e (AddMonoidAlgebra.single m.toAdd 1)
  map_one' := by
    change (-1 : ℂ) ^ (0 : ℤ) * e (1 : ChartRing ℂ s) = 1
    simp
  map_mul' a b := by
    change (-1 : ℂ) ^ (a.toAdd.val 0 + b.toAdd.val 0) * e (AddMonoidAlgebra.single (a.toAdd + b.toAdd) 1) = _
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← one_mul (1 : ℂ), ← AddMonoidAlgebra.single_mul_single, map_mul]
    ring

private def signTwistedEvaluation {s : Finset (Fin 6)} (e : ChartRing ℂ s →+* ℂ) : ChartRing ℂ s →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (e.comp AddMonoidAlgebra.singleZeroRingHom) (signMonomialEvaluation e)
    (fun _ _ => mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem signTwistedEvaluation_single {s : Finset (Fin 6)} (e : ChartRing ℂ s →+* ℂ)
    (m : characterMonoid s) (d : ℂ) : signTwistedEvaluation e (AddMonoidAlgebra.single m d) =
      (-1 : ℂ) ^ m.val 0 * e (AddMonoidAlgebra.single m d) := by
  rw [signTwistedEvaluation, AddMonoidAlgebra.liftNCRingHom_single]
  change e (AddMonoidAlgebra.single 0 d) * ((-1 : ℂ) ^ m.val 0 * e (AddMonoidAlgebra.single m 1)) = _
  have h : (AddMonoidAlgebra.single 0 d : ChartRing ℂ s) * AddMonoidAlgebra.single m 1 = AddMonoidAlgebra.single m d := by
    simp [AddMonoidAlgebra.single_mul_single]
  rw [← h, map_mul]
  ring

private theorem sign_exponent_sum (i : MaximalChart) (m : characterMonoid (chartFacets i)) :
    (∑ k : Fin 3, toricVertexSignExponent i k * (chartNatCoordinates i m k : ℤ)) = m.val 0 := by
  have h (k : Fin 3) : (chartNatCoordinates i m k : ℤ) = chartCoordinates i m.val k :=
    Int.toNat_of_nonneg (m.property _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  simp only [h, toricVertexSignExponent]
  have hEq := congrFun (fromChartCoordinates_chart i m.val) 0
  simp only [fromChartCoordinates, Finset.sum_apply, zsmul_eq_mul] at hEq
  exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans hEq

private theorem sign_chart_evaluation_single (i : MaximalChart) (z : V)
    (m : characterMonoid (chartFacets i)) (d : ℂ) :
    toricComplexChartEvaluation i (complexVertexSignMap i z) (AddMonoidAlgebra.single m d) =
      (-1 : ℂ) ^ m.val 0 * toricComplexChartEvaluation i z (AddMonoidAlgebra.single m d) := by
  change MvPolynomial.aeval (complexVertexSignMap i z) (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single m d)) =
    (-1 : ℂ) ^ m.val 0 * MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single m d))
  simp only [maximalChartRingEquiv_single, MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply]
  rw [Finsupp.prod_fintype _ _ (fun k => pow_zero _), Finsupp.prod_fintype _ _ (fun k => pow_zero _)]
  change d * (∏ k, ((-1 : ℂ) ^ toricVertexSignExponent i k * z k) ^ chartNatCoordinates i m k) =
    (-1 : ℂ) ^ m.val 0 * (d * ∏ k, z k ^ chartNatCoordinates i m k)
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  have hSign : (∏ k : Fin 3, ((-1 : ℂ) ^ toricVertexSignExponent i k) ^ chartNatCoordinates i m k) = (-1 : ℂ) ^ m.val 0 := by
    simp_rw [← zpow_natCast, ← zpow_mul]
    rw [Fin.prod_univ_three, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h := sign_exponent_sum i m
    rw [Fin.sum_univ_three] at h
    rw [h]
  rw [hSign]
  ring

private theorem sign_eval_restrict {s : Finset (Fin 6)} (i : MaximalChart) (hs : s ⊆ chartFacets i)
    (z : V) (e : ChartRing ℂ s →+* ℂ)
    (he : e.comp (restrictChartRing ℂ hs).toRingHom = toricComplexChartEvaluation i z) :
    (signTwistedEvaluation e).comp (restrictChartRing ℂ hs).toRingHom = toricComplexChartEvaluation i (complexVertexSignMap i z) := by
  have hSingle (m : characterMonoid (chartFacets i)) (d : ℂ) :
      ((signTwistedEvaluation e).comp (restrictChartRing ℂ hs).toRingHom) (AddMonoidAlgebra.single m d) =
        toricComplexChartEvaluation i (complexVertexSignMap i z) (AddMonoidAlgebra.single m d) := by
    change signTwistedEvaluation e (restrictChartRing ℂ hs (AddMonoidAlgebra.single m d)) = _
    rw [restrictChartRing_single, signTwistedEvaluation_single]
    have h := DFunLike.congr_fun he (AddMonoidAlgebra.single m d)
    change e (restrictChartRing ℂ hs (AddMonoidAlgebra.single m d)) = _ at h
    rw [restrictChartRing_single] at h
    rw [h, sign_chart_evaluation_single]
    rfl
  exact AddMonoidAlgebra.ringHom_ext (hSingle 0) (fun m => hSingle m 1)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricComplexVertexMap_sign_compatible (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexVertexMap i (complexVertexSignMap i z) = toricComplexVertexMap j (complexVertexSignMap j w) := by
  obtain ⟨e, hl, hr⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  let g := signTwistedEvaluation e
  have hL := sign_eval_restrict i Finset.inter_subset_left z e hl
  have hR := sign_eval_restrict j Finset.inter_subset_right w e hr
  let y := Spec.map (CommRingCat.ofHom g)
  have hPoint (k : MaximalChart) (v : V) :
      complexAffinePoint v ≫ hBranchPolynomialChart ℂ k =
        Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation k v)) ≫ maximalChartInclusion ℂ k := by
    rw [hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  have hLeft : y ≫ faceMap ℂ (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) =
      Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation i (complexVertexSignMap i z))) := by
    rw [faceMap, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hL
  have hRight : y ≫ faceMap ℂ (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) =
      Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation j (complexVertexSignMap j w))) := by
    rw [faceMap, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hR
  have hBase : complexAffinePoint (complexVertexSignMap i z) ≫ hBranchPolynomialChart ℂ i =
      complexAffinePoint (complexVertexSignMap j w) ≫ hBranchPolynomialChart ℂ j := by
    rw [hPoint, hPoint, ← hLeft, ← hRight, Category.assoc, Category.assoc, commonFace_comp_eq]
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
  apply Subtype.ext
  change complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap i (complexVertexSignMap i z)).val =
    complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap j (complexVertexSignMap j w)).val
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint, hBase]

/-- The sign transformations are compatible on the actual real vertex charts. -/
theorem toricRealVertexMap_sign_compatible (i j : MaximalChart) (z w : U)
    (h : toricRealVertexMap i z = toricRealVertexMap j w) :
    toricRealVertexMap i (toricRealVertexSignMap i z) = toricRealVertexMap j (toricRealVertexSignMap j w) := by
  apply Subtype.ext
  change toricComplexVertexMap i (realToricCoordinateInclusion (toricRealVertexSignMap i z)) =
    toricComplexVertexMap j (realToricCoordinateInclusion (toricRealVertexSignMap j w))
  rw [realToComplex_signMap, realToComplex_signMap]
  exact toricComplexVertexMap_sign_compatible i j _ _ (congrArg Subtype.val h)

private theorem realVertex_exists (q : R) : ∃ i z, toricRealVertexMap i z = q := by
  obtain ⟨i, w, hw⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
  change toricComplexVertexMap i w = q.val at hw
  have hW : toricComplexVertexMap i w ∈ toricRealPoints := hw.symm ▸ q.property
  let z := realToricCoordinateProjection w
  have hZ : realToricCoordinateInclusion z = w :=
    funext ((toricComplexVertexMap_mem_realPoints_iff i w).mp hW)
  exact ⟨i, z, Subtype.ext ((congrArg (toricComplexVertexMap i) hZ).trans hw)⟩

/-- The globally defined real toric involution from the first lattice sign. -/
def toricRealSignInvolution (q : R) : R :=
  toricRealVertexMap (realVertex_exists q).choose
    (toricRealVertexSignMap (realVertex_exists q).choose (realVertex_exists q).choose_spec.choose)

@[simp] theorem toricRealSignInvolution_vertexMap (i : MaximalChart) (z : U) :
    toricRealSignInvolution (toricRealVertexMap i z) = toricRealVertexMap i (toricRealVertexSignMap i z) :=
  toricRealVertexMap_sign_compatible _ _ _ _ (realVertex_exists (toricRealVertexMap i z)).choose_spec.choose_spec

@[simp] theorem toricRealSignInvolution_involutive (q : R) :
    toricRealSignInvolution (toricRealSignInvolution q) = q := by
  obtain ⟨i, z, rfl⟩ := realVertex_exists q
  simp [signMap_involutive]

end

end Uniruledness.AbelianCover
