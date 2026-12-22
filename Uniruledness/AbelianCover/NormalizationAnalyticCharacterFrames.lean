import Uniruledness.AbelianCover.NormalizationBranchCorrectionOverlap
import Uniruledness.AbelianCover.NormalizationComplexScalarCharacter

/-!
# Character frame functions on the actual toric vertex preimages
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

/-- A representative of the projective radicals scaled so that
their cubes give the four branch equations of the specified chart. -/
structure VertexCharacterFrameData (i : MaximalChart) (z : V) (q : Z) where
  roots : Fin 4 → ℂ
  roots_ne_zero : roots ≠ 0
  scale : ℂ
  projective_eq : Projectivization.mk ℂ roots roots_ne_zero = q.val.2
  cubes : ∀ b, scale * roots b ^ 3 = MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b)

/-- The homogeneous expression corresponding to a character. -/
def VertexCharacterFrameData.value {i : MaximalChart} {z : V} {q : Z}
    (D : VertexCharacterFrameData i z q) (a : CoverCharacter) : ℂ :=
  D.scale ^ characterDegree a * ∏ b, D.roots b ^ branchResidue a b

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The value of a character depends only on the projective radicals and
the prescribed affine coefficients of the branch equations. -/
theorem VertexCharacterFrameData.value_eq {i : MaximalChart} {z : V} {q : Z}
    (D E : VertexCharacterFrameData i z q) (a : CoverCharacter) : D.value a = E.value a := by
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (D.projective_eq.trans E.projective_eq.symm)
  have ht' (b : Fin 4) : t * E.roots b = D.roots b := congrFun ht b
  have hNonzero : ∃ b, E.roots b ≠ 0 := by
    by_contra! h
    exact E.roots_ne_zero (funext h)
  obtain ⟨b, hb⟩ := hNonzero
  have hScale : D.scale * t ^ 3 = E.scale := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hb)
    rw [mul_assoc, ← mul_pow, ht', D.cubes, E.cubes]
  have hDegree : (∑ b, branchResidue a b) = 3 * characterDegree a :=
    (Nat.mul_div_cancel' (branchResidue_sum_dvd a)).symm
  unfold VertexCharacterFrameData.value
  simp_rw [← ht', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegree, pow_mul,
    ← mul_assoc, ← mul_pow, hScale]

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- The decoded radical vector gives the character frame data in any
toric vertex frame containing its base point. -/
def NormalizationComplexAnalyticChart.vertexCharacterFrameData
    (A : NormalizationComplexAnalyticChart) (i : MaximalChart) (z x : V) (hx : x ∈ A.chart.target)
    (hq : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i z)
    (hEq : cubicChartSolution
      (fun w => MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)))
      (fun j w => MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
      (A.decode x)) : VertexCharacterFrameData i z (A.chart.symm x) := by
  let w := (A.decode x).1
  let v := (A.decode x).2
  let π := A.radicalOrder
  have hBase : toricComplexVertexMap A.baseIndex w = normalizationComplexProjection (A.chart.symm x) :=
    (normalizationChart_baseChart_eq_vertexMap A) ▸ (A.base_coordinate x hx).symm
  let D := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (π 3))
  refine ⟨branchComplexRadicalVector π v, branchComplexRadicalVector_ne_zero π v, D, ?_, ?_⟩
  · rw [← branchComplexProjectiveChart_eq_mk_radicalVector]
    exact (A.radical_coordinate x hx).symm
  · intro b
    let m := toricComplexBranchFrameChange i A.baseIndex z
    have hChange := (toricComplexBranchFrameChange_spec i A.baseIndex z w (hq.symm.trans hBase.symm)).2.2
    have hD : D = m * MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex (π 3)) :=
      hChange (π 3)
    have hLocal (b : Fin 4) :
        MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex (π 3)) *
          branchComplexRadicalVector π v b ^ 3 =
            MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex b) := by
      obtain ⟨j, rfl⟩ := π.surjective b
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · rw [branchComplexRadicalVector_numerator]
        exact (mul_comm _ _).trans ((eq_div_iff hEq.1).mp (hEq.2 j))
    rw [hD, mul_assoc, hLocal, hChange]

/-- The explicit mixed charts supply the character frame data on
every toric vertex preimage. -/
theorem normalizationVertexCharacterFrameData_nonempty (i : MaximalChart) (z : V) (q : Z)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z) :
    Nonempty (VertexCharacterFrameData i z q) := by
  obtain ⟨_, _, A, hA, _, _, _, _, _, _, _, hEq⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations q
  let x := A.chart q
  have hX : A.chart.symm x = q := A.chart.left_inv hA
  refine ⟨hX ▸ A.vertexCharacterFrameData i z x (A.chart.map_source hA) ?_ (hEq x (A.chart.map_source hA))⟩
  rw [hX]
  exact hq

/-- The analytic character frame on the preimage of one toric vertex
at the specified point in its coordinate space. -/
def normalizationVertexCharacterFrameValue (i : MaximalChart) (z : V) (q : Z)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z) (a : CoverCharacter) : ℂ :=
  (Classical.choice (normalizationVertexCharacterFrameData_nonempty i z q hq)).value a

/-- Any projective radical representative with the prescribed cube
values evaluates the same character frame. -/
theorem normalizationVertexCharacterFrameValue_eq (i : MaximalChart) (z : V) (q : Z)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z)
    (D : VertexCharacterFrameData i z q) (a : CoverCharacter) :
    normalizationVertexCharacterFrameValue i z q hq a = D.value a :=
  VertexCharacterFrameData.value_eq _ _ _

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projective character frame evaluated in any mixed chart is
the product of the radical ratios with their relabeled weights. -/
theorem normalizationVertexCharacterFrameValue_mixedChart
    (A : NormalizationComplexAnalyticChart) (i : MaximalChart) (z x : V) (hx : x ∈ A.chart.target)
    (hq : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i z)
    (hEq : cubicChartSolution
      (fun w => MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)))
      (fun j w => MvPolynomial.aeval w (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
      (A.decode x)) (a : CoverCharacter) :
    normalizationVertexCharacterFrameValue i z (A.chart.symm x) hq a =
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (A.radicalOrder 3)) ^ characterDegree a *
        ∏ j, (A.decode x).2 j ^ (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ) := by
  rw [normalizationVertexCharacterFrameValue_eq i z (A.chart.symm x) hq
    (A.vertexCharacterFrameData i z x hx hq hEq)]
  change _ * (∏ b, branchComplexRadicalVector A.radicalOrder (A.decode x).2 b ^ branchResidue a b) =
    _ * _
  congr 1
  rw [← Fintype.prod_equiv A.radicalOrder (fun j =>
    branchComplexRadicalVector A.radicalOrder (A.decode x).2 (A.radicalOrder j) ^
      branchResidue a (A.radicalOrder j)) _ (fun _ => rfl), Fin.prod_univ_castSucc]
  simp only [branchComplexRadicalVector_numerator, show Fin.last 3 = (3 : Fin 4) from rfl,
    branchComplexRadicalVector_denominator, one_pow, mul_one]
  rfl

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the actual normalization, the scalar character frame changes by
the appropriate power of the common branch Cartier unit. -/
theorem normalizationVertexCharacterFrameValue_changeFrame
    (i j : MaximalChart) (z w : V) (q : Z)
    (hi : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hj : normalizationComplexProjection q = toricComplexVertexMap j w) (a : CoverCharacter) :
    normalizationVertexCharacterFrameValue i z q hi a =
      toricComplexBranchFrameChange i j z ^ characterDegree a *
        normalizationVertexCharacterFrameValue j w q hj a := by
  let D := Classical.choice (normalizationVertexCharacterFrameData_nonempty j w q hj)
  let m := toricComplexBranchFrameChange i j z
  let E : VertexCharacterFrameData i z q := {
    roots := D.roots
    roots_ne_zero := D.roots_ne_zero
    projective_eq := D.projective_eq
    scale := m * D.scale
    cubes := fun b => by
      rw [mul_assoc, D.cubes, (toricComplexBranchFrameChange_spec i j z w (hi.symm.trans hj)).2.2]
  }
  rw [normalizationVertexCharacterFrameValue_eq i z q hi E,
    normalizationVertexCharacterFrameValue_eq j w q hj D]
  simp only [VertexCharacterFrameData.value, E, m, mul_pow, mul_assoc]

end

end Uniruledness.AbelianCover
