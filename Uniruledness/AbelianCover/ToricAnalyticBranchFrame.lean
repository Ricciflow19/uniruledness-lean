import Uniruledness.AbelianCover.ToricAnalyticFrameCech
import Uniruledness.AbelianCover.HolomorphicBranchDivision

/-!
# Common torus expression of the four branch sections
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

/-- Polynomial coefficient of the branch section in a vertex Cartier frame. -/
def toricAnalyticBranchCoefficient (b : Fin 4) (i : MaximalChart) (z : V) : ℂ :=
  MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b)

theorem toricAnalyticBranchCoefficient_differentiable (b : Fin 4) (i : MaximalChart) :
    Differentiable ℂ (toricAnalyticBranchCoefficient b i) :=
  fun z => (complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i b) z).differentiableAt

theorem toricAnalyticTransportFrame_branchCoefficient (b : Fin 4) (i j : MaximalChart)
    (J : Finset MaximalChart) (hj : j ∈ J) {x : V}
    (hx : x ∈ puncturedCoordinates (toricCechPuncturedCoordinates i J)) :
    toricAnalyticTransportFrame (boundaryDivisor 5) i j (toricAnalyticBranchCoefficient b j) x =
      toricAnalyticBranchCoefficient b i x := by
  have h := (toricAnalyticVertexCoordinates_spec i j J hj hx).1.symm
  obtain ⟨e, he, hB⟩ := toricComplexVertexMap_branchEquations_changeFrame i j _ _ h
  change (toricComplexDivisorFrameChange (boundaryDivisor 5) i j x)⁻¹ *
    toricAnalyticBranchCoefficient b j (toricAnalyticVertexCoordinates i j x) = _
  rw [(toricComplexDivisorFrameChange_eq_evaluation (boundaryDivisor 5) i j x e he).2, inv_inv]
  exact (hB b).symm

/-- Expression of the actual branch section in the common torus frame. -/
def toricAnalyticBranchCommonFrame (b : Fin 4) :=
  toricAnalyticNormalizeFrame (boundaryDivisor 5) 0 (toricAnalyticBranchCoefficient b 0)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAnalyticNormalizeFrame_branchCoefficient (b : Fin 4) (i : MaximalChart) (z : V)
    (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame (boundaryDivisor 5) i (toricAnalyticBranchCoefficient b i) z =
      toricAnalyticBranchCommonFrame b z := by
  unfold toricAnalyticBranchCommonFrame
  rw [← toricAnalyticNormalizeFrame_transport (boundaryDivisor 5) i 0 _ _ hz]
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  have hx : x ∈ puncturedCoordinates (toricCechPuncturedCoordinates i {i, 0}) :=
    fun t _ => toricVertexMonomialChange_ne_zero 0 i (fun u => hz u (Finset.mem_univ _)) t
  have he := toricAnalyticTransportFrame_branchCoefficient b i 0 {i, 0} (by simp) hx
  let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter (boundaryDivisor 5) i))
  exact congrArg (fun u : ℂ => toricLaurentMonomial x m • u) he.symm

theorem toricAnalyticBranchCommonFrame_nonzero_dense (b : Fin 4) :
    Dense {z | toricAnalyticBranchCommonFrame b z ≠ 0} := by
  have hDense : Dense torus := by
    simpa [puncturedCoordinates, Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  apply (hDense.inter_of_isOpen_left (hBranchPolynomialSection_nonzero_dense 0 b)
    (isOpen_puncturedCoordinates _)).mono
  intro z hz
  have hZ (t : Fin 3) := hz.1 t (Finset.mem_univ t)
  have hSelf := (toricComplexVertexMap_openEmbedding 0).injective
    (toricComplexVertexMap_monomial_change 0 0 z hZ)
  change toricAnalyticBranchCommonFrame b z ≠ 0
  unfold toricAnalyticBranchCommonFrame toricAnalyticNormalizeFrame
  rw [hSelf, smul_eq_mul]
  apply mul_ne_zero _ hz.2
  unfold toricLaurentMonomial
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hZ 0)) (zpow_ne_zero _ (hZ 1)))
    (zpow_ne_zero _ (hZ 2))

end

end Uniruledness.AbelianCover
