import Uniruledness.AbelianCover.FermatPowerComplexPoints
import Uniruledness.AbelianCover.FermatTranslationManifold
import Uniruledness.AbelianCover.NormalizationCoordinateWallGluing
import Uniruledness.AbelianCover.NormalizationProjectiveRadicalPoint
import Uniruledness.AbelianCover.NormalizationProjectiveRadicalAnalytic
import Uniruledness.AbelianCover.ToricVertexChartRaySections

/-!
# A Fermat component of the inverse image of the H wall

On the component where the first two homogeneous radicals agree, the
remaining coordinates satisfy a diagonal cubic. Its projection to the wall
is given by the ratio of two homogeneous cubics.
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter Set Uniruledness.AppendixA
open scoped BigOperators LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve

private def rhoZero : ℂ := (IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 3)).choose

private def rhoTwo : ℂ := (IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 3)).choose

private theorem rhoZero_cube : rhoZero ^ 3 = 2 :=
  (IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 3)).choose_spec

private theorem rhoTwo_cube : rhoTwo ^ 3 = -3 :=
  (IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 3)).choose_spec

private theorem rhoZero_ne_zero : rhoZero ≠ 0 := by
  intro h
  simpa [h] using rhoZero_cube

private theorem rhoTwo_ne_zero : rhoTwo ≠ 0 := by
  intro h
  simpa [h] using rhoTwo_cube

/-- The diagonal scaling that identifies the radical component with the Fermat cubic. -/
def hWallFermatRadicalLinearMap : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun v := ![v 0 / rhoZero, v 0 / rhoZero, v 1 / rhoTwo, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_div]
  map_smul' k v := by ext i; fin_cases i <;> simp [mul_div_assoc]

theorem hWallFermatRadicalLinearMap_injective : Function.Injective hWallFermatRadicalLinearMap := by
  intro u v h
  funext i
  fin_cases i
  · exact (div_left_inj₀ rhoZero_ne_zero).mp (congrFun h 0)
  · exact (div_left_inj₀ rhoTwo_ne_zero).mp (congrFun h 2)
  · exact congrFun h 3

private def radical (q : E) : Fin 4 → ℂ := hWallFermatRadicalLinearMap q.val.rep

private theorem radical_ne_zero (q : E) : radical q ≠ 0 := by
  intro h
  apply q.val.rep_ne_zero
  apply hWallFermatRadicalLinearMap_injective
  simpa only [radical, map_zero] using h

private theorem radical_first (q : E) : radical q 1 = radical q 0 := rfl

private theorem radical_diagonal (q : E) :
    2 * radical q 0 ^ 3 - 3 * radical q 2 ^ 3 + radical q 3 ^ 3 = 0 := by
  have h := q.property
  change (∑ i : Fin 3, q.val.rep i ^ 3) = 0 at h
  rw [Fin.sum_univ_three] at h
  change 2 * (q.val.rep 0 / rhoZero) ^ 3 - 3 * (q.val.rep 1 / rhoTwo) ^ 3 +
    q.val.rep 2 ^ 3 = 0
  rw [div_pow, rhoZero_cube, div_pow, rhoTwo_cube]
  linear_combination h

private def numerator (q : E) : ℂ := radical q 0 ^ 3
private def denominator (q : E) : ℂ := radical q 2 ^ 3 - numerator q

private theorem numerator_or_denominator (q : E) :
    denominator q ≠ 0 ∨ numerator q ≠ 0 := by
  by_contra! h
  have h₀ : radical q 0 = 0 := eq_zero_of_pow_eq_zero h.2
  have h₂ : radical q 2 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    simpa only [denominator, h.2, sub_zero] using h.1
  have h₃ : radical q 3 = 0 := by
    have hd := radical_diagonal q
    simp [h₀, h₂] at hd
    exact hd
  apply radical_ne_zero q
  ext i
  fin_cases i
  · exact h₀
  · exact (radical_first q).trans h₀
  · exact h₂
  · exact h₃

/-- At least one homogeneous denominator is nonzero on the Fermat cubic. -/
theorem hWallFermatLift_has_parameterDomain (q : E) :
    ((hWallFermatRadicalLinearMap q.val.rep) 2 ^ 3 -
      (hWallFermatRadicalLinearMap q.val.rep) 0 ^ 3 ≠ 0) ∨
      (hWallFermatRadicalLinearMap q.val.rep) 0 ^ 3 ≠ 0 :=
  numerator_or_denominator q

/-- The parameter of the wall's finite chart, for nonzero denominator. -/
def hWallFermatLeftParameter (q : E) : ℂ := numerator q / denominator q

/-- The parameter of the wall's other chart, for nonzero numerator. -/
def hWallFermatRightParameter (q : E) : ℂ := denominator q / numerator q

private theorem hWallFermat_branch_left (q : E) (h : denominator q ≠ 0) (b : Fin 4) :
    radical q b ^ 3 = denominator q *
      MvPolynomial.aeval (wallComplexAffineAxis 3 0 (hWallFermatLeftParameter q))
        (hBranchPolynomialSection ℂ (wallChart 3 0) b) := by
  rw [toricCoordinateWall_H_branch_value_left, hWallFermatLeftParameter, mul_add, mul_div_cancel₀ _ h]
  have hd := radical_diagonal q
  fin_cases b <;> simp [numerator, denominator, radical_first]
  linear_combination hd

private theorem hWallFermat_branch_right (q : E) (h : numerator q ≠ 0) (b : Fin 4) :
    radical q b ^ 3 = numerator q *
      MvPolynomial.aeval (wallComplexAffineAxis 3 1 (hWallFermatRightParameter q))
        (hBranchPolynomialSection ℂ (wallChart 3 1) b) := by
  rw [toricCoordinateWall_H_branch_value_right, hWallFermatRightParameter, mul_add, mul_one,
    ← mul_assoc, mul_comm (numerator q), mul_assoc, mul_div_cancel₀ _ h]
  have hd := radical_diagonal q
  fin_cases b <;> simp [numerator, denominator, radical_first]
  linear_combination hd

private abbrev P := normalizationComplexPoints

/-- The lift on the finite parameter chart of the H wall. -/
def hWallFermatLeft (q : E) (h : denominator q ≠ 0) : P :=
  ⟨((toricWallAffineParametrization 3 0 (hWallFermatLeftParameter q)).val,
        Projectivization.mk ℂ (radical q) (radical_ne_zero q)),
    normalizationProjectiveRadicalPoint_mem (wallChart 3 0) _ _ _ _ h
      (hWallFermat_branch_left q h)⟩

/-- The lift on the inverse parameter chart of the H wall. -/
def hWallFermatRight (q : E) (h : numerator q ≠ 0) : P :=
  ⟨((toricWallAffineParametrization 3 1 (hWallFermatRightParameter q)).val,
        Projectivization.mk ℂ (radical q) (radical_ne_zero q)),
    normalizationProjectiveRadicalPoint_mem (wallChart 3 1) _ _ _ _ h
      (hWallFermat_branch_right q h)⟩

theorem hWallFermatLeft_eq_right (q : E) (hD : denominator q ≠ 0) (hN : numerator q ≠ 0) :
    hWallFermatLeft q hD = hWallFermatRight q hN := by
  apply Subtype.ext
  apply Prod.ext
  · have h := toricWallAffineParametrization_inv 3 (hWallFermatLeftParameter q)
      (div_ne_zero hN hD)
    rw [hWallFermatLeftParameter, inv_div, ← hWallFermatRightParameter] at h
    exact congrArg Subtype.val h
  · rfl

/-- The Fermat cubic mapped into the normalization above the H wall. -/
def hWallFermatLift (q : E) : P :=
  if h : denominator q ≠ 0 then hWallFermatLeft q h else
    hWallFermatRight q ((numerator_or_denominator q).resolve_left h)

theorem hWallFermatLift_eq_left (q : E) (h : denominator q ≠ 0) :
    hWallFermatLift q = hWallFermatLeft q h := dite_eq_left h

theorem hWallFermatLift_eq_right (q : E) (h : numerator q ≠ 0) :
    hWallFermatLift q = hWallFermatRight q h := by
  by_cases hD : denominator q ≠ 0
  · exact (hWallFermatLift_eq_left q hD).trans (hWallFermatLeft_eq_right q hD h)
  · exact dite_eq_right hD

/-- The radical factor of the lift is induced by an injective linear transformation. -/
theorem hWallFermatLift_radical (q : E) :
    (hWallFermatLift q).val.2 =
      Projectivization.map hWallFermatRadicalLinearMap hWallFermatRadicalLinearMap_injective q.val := by
  rw [← Projectivization.mk_rep q.val, Projectivization.map_mk]
  by_cases hD : denominator q ≠ 0
  · rw [hWallFermatLift_eq_left q hD]
    rfl
  · rw [hWallFermatLift_eq_right q ((numerator_or_denominator q).resolve_left hD)]
    rfl

theorem hWallFermatLift_injective : Function.Injective hWallFermatLift := by
  intro q q' h
  have hEq := congrArg (fun p : P => p.val.2) h
  rw [hWallFermatLift_radical, hWallFermatLift_radical] at hEq
  exact Subtype.ext (Projectivization.map_injective hWallFermatRadicalLinearMap
    hWallFermatRadicalLinearMap_injective hEq)


private abbrev V := Fin 3 → ℂ

set_option backward.isDefEq.respectTransparency false in
/-- The entire component lies outside the inverse image of the exceptional divisor. -/
theorem hWallFermatLift_avoids_rayZero (q : E) :
    toricComplexPointSupport (normalizationComplexProjection (hWallFermatLift q)) ∉ rayBoundarySet ℂ 0 := by
  rcases numerator_or_denominator q with h | h
  · rw [hWallFermatLift_eq_left q h]
    change toricComplexPointSupport (toricComplexVertexMap (wallChart 3 0)
      (wallComplexAffineAxis 3 0 (hWallFermatLeftParameter q))) ∉ rayBoundarySet ℂ 0
    rw [toricComplexVertexMap_mem_rayBoundary_iff, vertexChart_rayEquation_eq_one _ _ (by decide), map_one]
    exact one_ne_zero
  · rw [hWallFermatLift_eq_right q h]
    change toricComplexPointSupport (toricComplexVertexMap (wallChart 3 1)
      (wallComplexAffineAxis 3 1 (hWallFermatRightParameter q))) ∉ rayBoundarySet ℂ 0
    rw [toricComplexVertexMap_mem_rayBoundary_iff, vertexChart_rayEquation_eq_one _ _ (by decide), map_one]
    exact one_ne_zero

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
/-- In any Fermat translation chart the base coordinates and homogeneous
radicals can be represented by locally holomorphic functions. -/
theorem hWallFermatLift_local_homogeneous
    (C : FermatProjectiveTranslationChart) (z : ℂ) (hz : z ∈ C.chart.target) :
    ∃ (e : Fin 2) (b : ℂ → V) (v : ℂ → Fin 4 → ℂ),
      AnalyticAt ℂ b z ∧ AnalyticAt ℂ v z ∧ (∀ w, v w ≠ 0) ∧
      (∀ᶠ w in 𝓝 z, normalizationComplexProjection (hWallFermatLift (C.chart.symm w)) =
        toricComplexVertexMap (wallChart 3 e) (b w)) ∧
      (∀ᶠ w in 𝓝 z, ∃ h : v w ≠ 0,
        (hWallFermatLift (C.chart.symm w)).val.2 = Projectivization.mk ℂ (v w) h) := by
  obtain ⟨r, hR, hRep, hOne, _⟩ := C.inverse_has_analytic_representative z hz
  let L := hWallFermatRadicalLinearMap
  let v (w : ℂ) := L (r w)
  have hNZ (w : ℂ) : v w ≠ 0 := by
    intro h
    have hr : r w = 0 := hWallFermatRadicalLinearMap_injective (h.trans (L.map_zero).symm)
    exact one_ne_zero ((hOne w).symm.trans (congrFun hr C.index))
  have hCoord (j : Fin 3) : AnalyticAt ℂ (fun w => r w j) z :=
    AnalyticAt.comp (f := r) (g := (ContinuousLinearMap.proj j : V →L[ℂ] ℂ))
      ((ContinuousLinearMap.proj j : V →L[ℂ] ℂ).analyticAt (r z)) hR
  have hV : AnalyticAt ℂ v z := by
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · exact (hCoord 0).div_const (c := rhoZero)
    · exact (hCoord 0).div_const (c := rhoZero)
    · exact (hCoord 1).div_const (c := rhoTwo)
    · exact hCoord 2
  let N (w : ℂ) := v w 0 ^ 3
  let D (w : ℂ) := v w 2 ^ 3 - N w
  let f (w : ℂ) := hWallFermatLift (C.chart.symm w)
  have hVj (j : Fin 4) : AnalyticAt ℂ (fun w => v w j) z :=
    AnalyticAt.comp (f := v) (g := (ContinuousLinearMap.proj j : (Fin 4 → ℂ) →L[ℂ] ℂ))
      ((ContinuousLinearMap.proj j : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt (v z)) hV
  have hN : AnalyticAt ℂ N z := (hVj 0).pow 3
  have hD : AnalyticAt ℂ D z := ((hVj 2).pow 3).sub hN
  have hScale : ∀ᶠ w in 𝓝 z, ∃ s : ℂˣ,
      numerator (C.chart.symm w) = (s : ℂ) ^ 3 * N w ∧
      denominator (C.chart.symm w) = (s : ℂ) ^ 3 * D w := by
    filter_upwards [hRep] with w hw
    obtain ⟨hNZr, hw⟩ := hw
    let q := C.chart.symm w
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
      ((Projectivization.mk_rep q.val).trans hw)
    have hRad : radical q = (s : ℂ) • v w := by
      change L q.val.rep = (s : ℂ) • L (r w)
      have h := congrArg L hs.symm
      change L q.val.rep = L ((s : ℂ) • r w) at h
      rw [L.map_smul] at h
      exact h
    have hN' : numerator q = (s : ℂ) ^ 3 * N w := by
      simp only [numerator, hRad, Pi.smul_apply, smul_eq_mul, mul_pow, N]
    refine ⟨s, hN', ?_⟩
    rw [denominator, hN', hRad, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sub]
  have hProj : ∀ᶠ w in 𝓝 z, ∃ h : v w ≠ 0,
      (f w).val.2 = Projectivization.mk ℂ (v w) h := by
    filter_upwards [hRep] with w hw
    obtain ⟨hNZr, hw⟩ := hw
    refine ⟨hNZ w, ?_⟩
    change (hWallFermatLift (C.chart.symm w)).val.2 = _
    rw [hWallFermatLift_radical, hw, Projectivization.map_mk]
  by_cases hD₀ : D z ≠ 0
  · let b (w : ℂ) := wallComplexAffineAxis 3 0 (N w / D w)
    have hb : AnalyticAt ℂ b z :=
      AnalyticAt.comp (f := fun w => N w / D w) (g := (wallComplexAffineAxis 3 0 : ℂ → V))
        ((wallComplexAffineAxis 3 0).analyticAt (N z / D z)) (hN.div hD hD₀)
    refine ⟨0, b, v, hb, hV, hNZ, ?_, hProj⟩
    filter_upwards [hD.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hD₀), hScale] with w hw hS
    obtain ⟨s, hN', hD'⟩ := hS
    have hDenom : denominator (C.chart.symm w) ≠ 0 :=
      hD'.symm ▸ mul_ne_zero (pow_ne_zero _ s.ne_zero) hw
    rw [hWallFermatLift_eq_left _ hDenom]
    change toricComplexVertexMap (wallChart 3 0) (wallComplexAffineAxis 3 0 (hWallFermatLeftParameter _)) = _
    rw [hWallFermatLeftParameter, hN', hD', mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)]
  · have hN₀ : N z ≠ 0 := by
      obtain ⟨s, hN', hD'⟩ := hScale.self_of_nhds
      have hD'₀ : denominator (C.chart.symm z) = 0 := by simp [hD', not_ne_iff.mp hD₀]
      have hn := (numerator_or_denominator (C.chart.symm z)).resolve_left (not_ne_iff.mpr hD'₀)
      intro h
      exact hn (by simp [hN', h])
    let b (w : ℂ) := wallComplexAffineAxis 3 1 (D w / N w)
    have hb : AnalyticAt ℂ b z :=
      AnalyticAt.comp (f := fun w => D w / N w) (g := (wallComplexAffineAxis 3 1 : ℂ → V))
        ((wallComplexAffineAxis 3 1).analyticAt (D z / N z)) (hD.div hN hN₀)
    refine ⟨1, b, v, hb, hV, hNZ, ?_, hProj⟩
    filter_upwards [hN.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hN₀), hScale] with w hw hS
    obtain ⟨s, hN', hD'⟩ := hS
    have hNum : numerator (C.chart.symm w) ≠ 0 :=
      hN'.symm ▸ mul_ne_zero (pow_ne_zero _ s.ne_zero) hw
    rw [hWallFermatLift_eq_right _ hNum]
    change toricComplexVertexMap (wallChart 3 1) (wallComplexAffineAxis 3 1 (hWallFermatRightParameter _)) = _
    rw [hWallFermatRightParameter, hN', hD', mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)]

set_option backward.isDefEq.respectTransparency false in
theorem hWallFermatLift_inverseChart_continuousAt (C : FermatProjectiveTranslationChart)
    (z : ℂ) (hz : z ∈ C.chart.target) : ContinuousAt (hWallFermatLift ∘ C.chart.symm) z := by
  obtain ⟨e, b, v, hb, hv, hNZ, hBase, hRad⟩ := hWallFermatLift_local_homogeneous C z hz
  let f := hWallFermatLift ∘ C.chart.symm
  have hB : ContinuousAt (normalizationComplexProjection ∘ f) z :=
    ((toricComplexVertexMap_openEmbedding (wallChart 3 e)).continuous.continuousAt.comp
      hb.continuousAt).congr (Filter.EventuallyEq.symm hBase)
  have hR : ContinuousAt (fun w => (f w).val.2) z := by
    have hh : ContinuousAt (fun w => (⟨v w, hNZ w⟩ : {u : Fin 4 → ℂ // u ≠ 0})) z :=
      hv.continuousAt.codRestrict (t := {u : Fin 4 → ℂ | u ≠ 0}) hNZ
    exact (Projectivization.continuous_mk'.continuousAt.comp hh).congr (hRad.mono (fun _ h => h.choose_spec.symm))
  exact normalizationComplexPointCoordinates_isEmbedding.isInducing.continuousAt_iff.mpr (hB.prodMk hR)

/-- The lift is continuous on the compact Fermat curve. -/
theorem hWallFermatLift_continuous : Continuous hWallFermatLift := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨C, hC⟩ := fermatProjectiveComplexCurve_has_translationChart q
  have hAt := hWallFermatLift_inverseChart_continuousAt C (C.chart q) (C.chart.map_source hC)
  have h := hAt.comp (C.chart.continuousAt hC)
  exact h.congr ((C.chart.open_source.eventually_mem hC).mono fun w hw =>
    congrArg hWallFermatLift (C.chart.left_inv hw))

/-- The lifted curve is holomorphic in both its translation charts and the
ordinary charts of the normalization, including above branch values. -/
theorem hWallFermatLift_chart_analyticAt (C : FermatProjectiveTranslationChart)
    (A : NormalizationComplexAnalyticChart) (z : ℂ) (hz : z ∈ C.chart.target)
    (hA : hWallFermatLift (C.chart.symm z) ∈ A.chart.source) :
    AnalyticAt ℂ (A.chart ∘ hWallFermatLift ∘ C.chart.symm) z := by
  obtain ⟨e, b, v, hb, hv, _, hBase, hRad⟩ := hWallFermatLift_local_homogeneous C z hz
  exact A.analyticAt_of_radicalRepresentative (hWallFermatLift ∘ C.chart.symm) z hA
    (hWallFermatLift_inverseChart_continuousAt C z hz) (wallChart 3 e) b v hb hv hBase hRad


private def recoverRadical (r : Fin 4 → ℂ) : V := ![rhoZero * r 0, rhoTwo * r 2, r 3]

private theorem recoverRadical_smul (s : ℂ) (r : Fin 4 → ℂ) :
    recoverRadical (s • r) = s • recoverRadical r := by
  ext j
  fin_cases j <;> simp [recoverRadical, mul_left_comm]

private theorem recoverRadical_linearMap (r : V) :
    recoverRadical (hWallFermatRadicalLinearMap r) = r := by
  ext j
  fin_cases j
  · exact mul_div_cancel₀ _ rhoZero_ne_zero
  · exact mul_div_cancel₀ _ rhoTwo_ne_zero
  · rfl

private theorem branchRadicalVector_analyticAt (π : Equiv.Perm (Fin 4)) (v : V) :
    AnalyticAt ℂ (branchComplexRadicalVector π) v := by
  apply AnalyticAt.pi
  intro j
  rw [← π.apply_symm_apply j]
  refine Fin.lastCases ?_ (fun k => ?_) (π.symm j)
  · change AnalyticAt ℂ (fun x => branchComplexRadicalVector π x (π 3)) v
    exact analyticAt_const.congr (Filter.Eventually.of_forall fun x =>
      (branchComplexRadicalVector_denominator π x).symm)
  · change AnalyticAt ℂ (fun x => branchComplexRadicalVector π x (π k.castSucc)) v
    exact ((ContinuousLinearMap.proj k : V →L[ℂ] ℂ).analyticAt v).congr
      (Filter.Eventually.of_forall fun x => (branchComplexRadicalVector_numerator π x k).symm)

private theorem recoveredRadical_analyticAt (π : Equiv.Perm (Fin 4)) (v : V) (j : Fin 3) :
    AnalyticAt ℂ (fun x => recoverRadical (branchComplexRadicalVector π x) j) v := by
  have h (k : Fin 4) : AnalyticAt ℂ (fun x => branchComplexRadicalVector π x k) v :=
    AnalyticAt.comp (f := branchComplexRadicalVector π)
      (g := (ContinuousLinearMap.proj k : (Fin 4 → ℂ) →L[ℂ] ℂ))
      ((ContinuousLinearMap.proj k : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt (branchComplexRadicalVector π v))
      (branchRadicalVector_analyticAt π v)
  fin_cases j
  · exact analyticAt_const.mul (h 0)
  · exact analyticAt_const.mul (h 2)
  · exact h 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the H-wall lift is nonzero, including at ramification points.
A local ratio of recovered projective radicals reads back the first Fermat coordinate. -/
theorem hWallFermatLift_chart_fderiv_one_ne_zero (C : FermatProjectiveTranslationChart)
    (A : NormalizationComplexAnalyticChart) (z : ℂ) (hz : z ∈ C.chart.target)
    (hA : hWallFermatLift (C.chart.symm z) ∈ A.chart.source) :
    fderiv ℂ (A.chart ∘ hWallFermatLift ∘ C.chart.symm) z 1 ≠ 0 := by
  let f : ℂ → P := hWallFermatLift ∘ C.chart.symm
  let G : ℂ → V := A.chart ∘ f
  let B : V → V := Prod.snd ∘ A.decode
  let pick (j : Fin 3) (y : V) := recoverRadical (branchComplexRadicalVector A.radicalOrder y) j
  let Q (y : V) := pick (C.index + 1) y / pick C.index y
  obtain ⟨r, _, hRep, hOne, hRd⟩ := C.inverse_has_analytic_representative z hz
  have hNear : ∀ᶠ w in 𝓝 z, pick C.index (B (G w)) ≠ 0 ∧ Q (B (G w)) = r w (C.index + 1) := by
    filter_upwards [hRep, (hWallFermatLift_inverseChart_continuousAt C z hz).eventually
      (A.chart.open_source.eventually_mem hA)] with w hw hwA
    obtain ⟨hn, hr⟩ := hw
    have hInv : A.chart.symm (G w) = f w := A.chart.left_inv hwA
    have hProj := A.radical_coordinate (G w) (A.chart.map_source hwA)
    rw [hInv] at hProj
    change (hWallFermatLift (C.chart.symm w)).val.2 =
      branchComplexProjectiveChart A.radicalOrder (B (G w)) at hProj
    rw [hWallFermatLift_radical, hr, Projectivization.map_mk, branchComplexProjectiveChart_eq_mk_radicalVector] at hProj
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hProj
    have hScale : hWallFermatRadicalLinearMap (r w) =
        (s : ℂ) • branchComplexRadicalVector A.radicalOrder (B (G w)) := hs.symm
    have hRec := congrArg recoverRadical hScale
    rw [recoverRadical_linearMap, recoverRadical_smul] at hRec
    have hAt (j : Fin 3) : r w j = (s : ℂ) * pick j (B (G w)) := congrFun hRec j
    have hDenom : (s : ℂ) * pick C.index (B (G w)) = 1 := (hAt C.index).symm.trans (hOne w)
    have hD : pick C.index (B (G w)) ≠ 0 := (mul_ne_zero_iff.mp (hDenom.trans_ne one_ne_zero)).2
    refine ⟨hD, (div_eq_iff hD).mpr ?_⟩
    rw [hAt (C.index + 1), mul_right_comm, hDenom, one_mul]
  have hQ : AnalyticAt ℂ Q (B (G z)) :=
    (recoveredRadical_analyticAt _ _ _).div (recoveredRadical_analyticAt _ _ _) hNear.self_of_nhds.1
  have hB : AnalyticAt ℂ B (G z) :=
    ((ContinuousLinearMap.snd ℂ V V).analyticAt (A.decode (G z))).comp
      (A.decode_analytic (G z) (A.chart.map_source hA))
  let H : V → ℂ := Q ∘ B
  have hH : AnalyticAt ℂ H (G z) := hQ.comp hB
  have hG : AnalyticAt ℂ G z := hWallFermatLift_chart_analyticAt C A z hz hA
  have heq : H ∘ G =ᶠ[𝓝 z] fun w => r w (C.index + 1) := hNear.mono (fun _ h => h.2)
  intro hZero
  apply hRd
  change fderiv ℂ G z 1 = 0 at hZero
  rw [← heq.deriv_eq, ← fderiv_apply_one_eq_deriv, fderiv_comp z hH.differentiableAt hG.differentiableAt,
    ContinuousLinearMap.comp_apply, hZero, map_zero]

end

end Uniruledness.AbelianCover
