import Uniruledness.AbelianCover.ToricAnalyticLogCoordinateTransport
import Uniruledness.AbelianCover.ToricFaceCotangentBasis
import Uniruledness.AbelianCover.ToricLaurentWeightShift
import Uniruledness.AbelianCover.ToricRegularCotangentCech

/-!
# Complex evaluation of the fixed logarithmic coordinates of regular forms
-/

namespace Uniruledness.AbelianCover

open Set KaehlerDifferential Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev D (s : Finset (Fin 6)) := Ω[ChartRing ℂ s⁄ℂ]

/-- Evaluate a regular form in the ordinary complex vertex covector frame. -/
def toricFaceComplexCovector {i : MaximalChart} {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i)
    (e : ChartRing ℂ s →+* ℂ) (ω : D s) : Ω :=
  ∑ t, e ((toricFaceCotangentBasis ℂ hi).repr ω t) • ContinuousLinearMap.proj t

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricStandardLogCotangent_faceBasis {i : MaximalChart}
    {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) (t : Fin 3) :
    toricStandardLogCotangent ℂ s (toricFaceCotangentBasis ℂ hi t) =
      fun j => (dualCharacter i t j : ChartRing ℂ s) *
        restrictChartRing ℂ hi (chartCoordinateMonomial ℂ i t) := by
  have hMatrix := congrFun₂ (toricStandardLogCotangent_matrix ℂ i)
  have hRestrict : toricStandardLogCotangent ℂ s (toricFaceCotangentBasis ℂ hi t) =
      fun j => restrictChartRing ℂ hi
        (toricStandardLogCotangent ℂ (chartFacets i) (maximalChartCotangentBasis ℂ i t) j) := by
    funext j
    simp only [toricStandardLogCotangent, LinearMap.pi_apply, toricFaceCotangentBasis_apply,
      maximalChartCotangentBasis_apply, toricRayCotangent_D, toricRayDerivation_restrict]
  rw [hRestrict]
  funext j
  have h := hMatrix j t
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.mul_diagonal] at h
  change toricStandardLogCotangent ℂ (chartFacets i) (maximalChartCotangentBasis ℂ i t) j =
    (dualCharacter i t j : ChartRing ℂ (chartFacets i)) * chartCoordinateMonomial ℂ i t at h
  rw [h, map_mul, map_intCast]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricFaceComplexCovector_logVector (i : MaximalChart) {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (x : V) (e : ChartRing ℂ s →+* ℂ)
    (he : ∀ t, e (restrictChartRing ℂ hi (chartCoordinateMonomial ℂ i t)) = x t)
    (ω : D s) (j : Fin 3) :
    toricAnalyticCovectorLogVector i x (toricFaceComplexCovector hi e ω) j =
      e (toricStandardLogCotangent ℂ s ω j) := by
  let b := toricFaceCotangentBasis ℂ hi
  have hForm : ω = ∑ t, b.repr ω t • b t := (b.sum_repr ω).symm
  have hLog : e (toricStandardLogCotangent ℂ s ω j) =
      ∑ t, e (b.repr ω t) * ((dualCharacter i t j : ℂ) * x t) := by
    conv_lhs => rw [hForm]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, b,
      toricStandardLogCotangent_faceBasis, map_intCast, he]
  have hEval (t : Fin 3) : toricFaceComplexCovector hi e ω (Pi.single t 1) = e (b.repr ω t) := by
    simp only [toricFaceComplexCovector, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single t]
    · simp [b]
    · intro k _ hk
      simp [hk]
    · simp
  rw [hLog]
  simp only [toricAnalyticCovectorLogVector, toricAnalyticLogCoordinates, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hEval]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private def toricComplexCharacterValue (i : MaximalChart) (x : V) (hx : ∀ t, x t ≠ 0) :
    Multiplicative Character →* ℂ where
  toFun m := ∏ t, x t ^ chartCoordinates i m.toAdd t
  map_one' := by simp [chartCoordinates]
  map_mul' m n := by
    change (∏ t, x t ^ chartCoordinates i (m.toAdd + n.toAdd) t) = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun t _ => by simp [chartCoordinates, zpow_add₀ (hx t)])

private def toricComplexTorusEvaluation (i : MaximalChart) (x : V) (hx : ∀ t, x t ≠ 0) :
    TorusRing ℂ →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    (toricComplexCharacterValue i x hx) (fun _ _ => mul_comm _ _)

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complex evaluation commutes with the shift of the Laurent
polynomial from its local Cartier frame to the common torus frame. -/
theorem toricComplexFaceEvaluation_constant_of_sectionOnTorus
    (d : InvariantDivisor) (i : MaximalChart) (s : Finset (Fin 6))
    (x : V) (hx : ∀ t, x t ≠ 0) (e : ChartRing ℂ s →+* ℂ)
    (he : ∀ (m : characterMonoid s) (r : ℂ),
      e (AddMonoidAlgebra.single m r) = r * ∏ t, x t ^ chartCoordinates i m.val t)
    (p : ChartRing ℂ s) (c : ℂ)
    (hp : sectionOnTorus ℂ d i s p = AddMonoidAlgebra.single 0 c) :
    toricLaurentMonomial x (toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i))) *
      e p = c := by
  let μ := toricLaurentMonomial x
    (toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i)))
  let E := toricComplexTorusEvaluation i x hx
  have hE (m : Character) (r : ℂ) :
      E (AddMonoidAlgebra.single m r) = r * ∏ t, x t ^ chartCoordinates i m t :=
    AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ) (toricComplexCharacterValue i x hx)
      (fun _ _ => mul_comm _ _) m r
  have hμ : μ = ∏ t, x t ^ (-chartCoordinates i (divisorLocalCharacter d i)) t := by
    rw [Fin.prod_univ_three]
    rfl
  have hShift : μ * e p = E (sectionOnTorus ℂ d i s p) := by
    change μ * e (AddMonoidAlgebra.ofCoeff p.coeff) =
      E (sectionOnTorus ℂ d i s (AddMonoidAlgebra.ofCoeff p.coeff))
    refine Finsupp.induction_linear (motive := fun x => μ * e (AddMonoidAlgebra.ofCoeff x) =
      E (sectionOnTorus ℂ d i s (AddMonoidAlgebra.ofCoeff x))) p.coeff ?_ ?_ ?_
    · simp
    · intro a b ha hb
      change μ * e (AddMonoidAlgebra.ofCoeff a + AddMonoidAlgebra.ofCoeff b) =
        E (sectionOnTorus ℂ d i s (AddMonoidAlgebra.ofCoeff a + AddMonoidAlgebra.ofCoeff b))
      rw [map_add, mul_add, map_add, map_add, ha, hb]
    · intro m r
      change μ * e (AddMonoidAlgebra.single m r) =
        E (sectionOnTorus ℂ d i s (AddMonoidAlgebra.single m r))
      rw [sectionOnTorus_single, he, hE, hμ, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl (fun t _ => by
        change x t ^ (-chartCoordinates i (divisorLocalCharacter d i)) t *
          x t ^ chartCoordinates i m.val t = x t ^ chartCoordinates i (m.val - divisorLocalCharacter d i) t
        rw [← zpow_add₀ (hx t)]
        congr 1
        simp [chartCoordinates, sub_eq_add_neg, add_comm])
  rw [hShift, hp, hE]
  simp [chartCoordinates]

end

end Uniruledness.AbelianCover
