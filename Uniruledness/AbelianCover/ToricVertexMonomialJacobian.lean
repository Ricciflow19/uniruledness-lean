import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation
import Uniruledness.AbelianCover.ToricMonomialJacobian

/-!
# The analytic toric chart Jacobian on the common torus
-/

namespace Uniruledness.AbelianCover

open Matrix Set Filter Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

private def toricCharacterMonomial (i : MaximalChart) (z : V) (hz : ∀ j, z j ≠ 0)
    (s : Finset (Fin 6)) : Multiplicative (characterMonoid s) →* ℂ where
  toFun m := ∏ j, z j ^ chartCoordinates i m.toAdd.val j
  map_one' := by simp [chartCoordinates]
  map_mul' a b := by
    change (∏ j, z j ^ chartCoordinates i (a.toAdd.val + b.toAdd.val) j) =
      (∏ j, z j ^ chartCoordinates i a.toAdd.val j) * ∏ j, z j ^ chartCoordinates i b.toAdd.val j
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [chartCoordinates, map_add, zpow_add₀ (hz j)]

private def toricCharacterEvaluation (i : MaximalChart) (z : V) (hz : ∀ j, z j ≠ 0)
    (s : Finset (Fin 6)) : ChartRing ℂ s →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (toricCharacterMonomial i z hz s) (fun _ _ => mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem toricCharacterEvaluation_single (i : MaximalChart) (z : V) (hz : ∀ j, z j ≠ 0)
    (s : Finset (Fin 6)) (m : characterMonoid s) (c : ℂ) :
    toricCharacterEvaluation i z hz s (AddMonoidAlgebra.single m c) =
      c * ∏ j, z j ^ chartCoordinates i m.val j :=
  AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ) (toricCharacterMonomial i z hz s)
    (fun _ _ => mul_comm _ _) m c

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a torus point, the analytic polynomial evaluation extends
to the evaluation of all Laurent characters on the common face. -/
theorem toricComplexFaceEvaluation_single (i : MaximalChart) {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (z : V) (hz : ∀ k, z k ≠ 0)
    (e : ChartRing ℂ s →+* ℂ)
    (he : e.comp (restrictChartRing ℂ hi).toRingHom = toricComplexChartEvaluation i z)
    (m : characterMonoid s) (c : ℂ) :
    e (AddMonoidAlgebra.single m c) = c * ∏ k, z k ^ chartCoordinates i m.val k := by
  let r := restrictChartRing ℂ hi
  let d := faceMonomial ℂ (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s
  let a := toricCharacterEvaluation i z hz s
  letI := r.toRingHom.toAlgebra
  letI : IsLocalization.Away d (ChartRing ℂ s) :=
    faceIsLocalization ℂ (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) hi
  have hSingle (t : characterMonoid (chartFacets i)) (c : ℂ) :
      a (r (AddMonoidAlgebra.single t c)) = toricComplexChartEvaluation i z (AddMonoidAlgebra.single t c) := by
    rw [restrictChartRing_single, toricCharacterEvaluation_single]
    change c * (∏ k, z k ^ chartCoordinates i t.val k) =
      MvPolynomial.aeval (R := ℂ) z (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single t c))
    rw [maximalChartRingEquiv_single, MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply,
      Finsupp.prod_fintype _ _ (fun k => pow_zero (z k))]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    have hInt : (chartNatCoordinates i t k : ℤ) = chartCoordinates i t.val k := Int.toNat_of_nonneg
      (t.property _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
    change z k ^ chartCoordinates i t.val k = z k ^ chartNatCoordinates i t k
    rw [← hInt, zpow_natCast]
  have hA : a.comp r.toRingHom = toricComplexChartEvaluation i z :=
    AddMonoidAlgebra.ringHom_ext (hSingle 0) (fun t => hSingle t 1)
  have hE : e = a := IsLocalization.ringHom_ext (Submonoid.powers d) (he.trans hA.symm)
  rw [hE]
  exact toricCharacterEvaluation_single i z hz _ m c

theorem toricComplexOverlapEvaluation_single (i j : MaximalChart) (z : V) (hz : ∀ k, z k ≠ 0)
    (e : ChartRing ℂ (chartOverlap i j) →+* ℂ)
    (he : e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z)
    (m : characterMonoid (chartOverlap i j)) (c : ℂ) :
    e (AddMonoidAlgebra.single m c) = c * ∏ k, z k ^ chartCoordinates i m.val k :=
  toricComplexFaceEvaluation_single i Finset.inter_subset_left z hz e he m c

/-- Exponents of the vertex coordinates of chart (j) in the
monomial coordinates of chart (i). -/
def toricVertexChangeExponents (i j : MaximalChart) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun b k => chartCoordinates i (dualCharacter j b) k

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the same ordinary torus point in two toric
vertex charts satisfy the integral monomial coordinate change. -/
theorem toricComplexVertexMap_eq_monomial (i j : MaximalChart) (z w : V) (hz : ∀ k, z k ≠ 0)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    w = toricMonomialMap (toricVertexChangeExponents i j) z := by
  obtain ⟨e, h₁, h₂⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  funext b
  let r := restrictChartRing ℂ (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
  have hValue := DFunLike.congr_fun h₂ (chartCoordinateMonomial ℂ j b)
  change e (r (chartCoordinateMonomial ℂ j b)) =
    MvPolynomial.aeval w (maximalChartRingEquiv ℂ j (chartCoordinateMonomial ℂ j b)) at hValue
  rw [maximalChartRingEquiv_coordinateMonomial, MvPolynomial.aeval_X] at hValue
  rw [← hValue, chartCoordinateMonomial, restrictChartRing_single,
    toricComplexOverlapEvaluation_single i j z hz e h₁, one_mul]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual analytic toric transition has the monomial Jacobian
at every point in the dense torus. -/
theorem toricComplexVertexChart_transition_jacobian_det_of_torus (i j : MaximalChart) (z : V)
    (hz : ∀ k, z k ≠ 0)
    (hOverlap : z ∈ ((toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)).source) :
    let T := (toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)
    (complexChartTransitionMatrix T z).det =
      ((toricVertexChangeExponents i j).det : ℂ) * (∏ k, T z k) / ∏ k, z k := by
  let T := (toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)
  let P := toricMonomialMap (toricVertexChangeExponents i j)
  have hTorus : ∀ᶠ y in 𝓝 z, ∀ k, y k ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (continuous_apply k).continuousAt.eventually (isOpen_compl_singleton.eventually_mem (hz k))
  have hNear : (T : V → V) =ᶠ[𝓝 z] P := by
    filter_upwards [T.open_source.eventually_mem hOverlap, hTorus] with y hy hY
    have hJ : toricComplexVertexMap i y ∈ (toricComplexVertexChart j).source := hy.2
    have hBase : toricComplexVertexMap i y = toricComplexVertexMap j (T y) :=
      ((toricComplexVertexChart j).left_inv hJ).symm
    exact toricComplexVertexMap_eq_monomial i j y (T y) hY hBase
  have hDet : (complexChartTransitionMatrix P z).det =
      ((toricVertexChangeExponents i j).det : ℂ) * (∏ k, P z k) / ∏ k, z k :=
    toricMonomialMap_jacobian_det _ _ hz
  change (complexChartTransitionMatrix (T : V → V) z).det =
    ((toricVertexChangeExponents i j).det : ℂ) * (∏ k, T z k) / ∏ k, z k
  rw [complexChartTransitionMatrix_det_eq_fderiv_det, hNear.fderiv_eq (𝕜 := ℂ),
    ← complexChartTransitionMatrix_det_eq_fderiv_det, hDet, ← hNear.eq_of_nhds]

end

end Uniruledness.AbelianCover
