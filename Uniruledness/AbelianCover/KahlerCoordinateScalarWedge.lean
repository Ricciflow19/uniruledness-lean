import Uniruledness.AbelianCover.CoordinateExteriorAlgebraAction
import Uniruledness.AbelianCover.KahlerScalarWedgeTrace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The scalar-curvature wedge identity for coordinate alternating forms
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [DecidableEq I]

private abbrev Covector := E →L[ℝ] ℝ
private abbrev TwoForm := E [⋀^Fin 2]→L[ℝ] ℝ

/-- The two-form given by the wedge of two covectors. -/
def coordinateCovectorPair (θ φ : Covector (E := E)) : TwoForm (E := E) :=
  coordinateWedgeOne θ (ofSubsingleton ℝ E ℝ 0 φ)

/-- A decomposable alternating form evaluated on two vectors. -/
theorem coordinateCovectorPair_apply (θ φ : Covector (E := E)) (u v : E) :
    coordinateCovectorPair θ φ ![u, v] = θ u * φ v - θ v * φ u := by
  have h0 : (0 : Fin 2).removeNth ![u, v] = fun _ => v := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![u, v] = fun _ => u := by
    funext i
    fin_cases i
    rfl
  rw [coordinateCovectorPair, coordinateWedgeOne, alternatizeUncurryFin_apply,
    Fin.sum_univ_two, h0, h1]
  change (-1 : ℤ) ^ (0 : ℕ) • (θ u * φ v) + (-1 : ℤ) ^ (1 : ℕ) • (θ v * φ u) = _
  simp [sub_eq_add_neg]

/-- In a frame arranged in complex planes, the mixed Ricci wedge equals
half of the real scalar trace times the Kähler volume form, with the usual
factor from the dimension. The left-hand two-forms are ordinary coordinate
alternating forms. -/
theorem kahlerCoordinateScalar_wedge_identity [Nonempty I] {K : Type*} (t : Finset K) (k : ℕ)
    (hDim : Fintype.card I = k + 1) (e : I → Fin 2 → Covector (E := E))
    (R : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hJ : ∀ u : I, R (u, 0) (u, 0) = R (u, 1) (u, 1))
    (i j : K → I) (a b : K → Fin 2) (c : K → ℝ) (hDifferent : ∀ u ∈ t, i u ≠ j u) :
    let η := ∑ u, coordinateCovectorPair (e u 0) (e u 1)
    let ρ := (∑ u, R (u, 1) (u, 1) • coordinateCovectorPair (e u 0) (e u 1)) +
      ∑ u ∈ t, c u • coordinateCovectorPair (e (i u) (a u)) (e (j u) (b u))
    (k + 1) • coordinateWedgeTwo ρ (coordinateTwoFormPower η k) =
      (R.trace / 2) • coordinateTwoFormPower η (k + 1) := by
  let W := ∑ u, exteriorCovectorPair (e u 0) (e u 1)
  let X := (∑ u, R (u, 1) (u, 1) • exteriorCovectorPair (e u 0) (e u 1)) +
    ∑ u ∈ t, c u • exteriorCovectorPair (e (i u) (a u)) (e (j u) (b u))
  have h :=
    kahlerScalar_wedge_identity t e R hJ i j a b c hDifferent
  have hAlg : (k + 1) • (X * W ^ k) = (R.trace / 2) • W ^ (k + 1) := by
    simpa only [hDim, Nat.add_sub_cancel, ← Algebra.smul_def] using h
  apply coordinateWedgeTwo_mul_power_eq_of_exterior X W _ _ _ _ k (k + 1) (R.trace / 2) hAlg
  · intro β n
    have hDiag := coordinateExteriorAction_sum_pairs Finset.univ
      (fun u => e u 0) (fun u => e u 1) (fun u => R (u, 1) (u, 1)) β n
    have hOff := coordinateExteriorAction_sum_pairs t
      (fun u => e (i u) (a u)) (fun u => e (j u) (b u)) c β n
    change coordinateExteriorAction X β (n + 2) = coordinateWedgeTwoLinearLeft (β n) _
    simp only [X, map_add, LinearMap.add_apply, Pi.add_apply]
    exact congrArg₂ (· + ·) hDiag hOff
  · intro β n
    simpa only [coordinateCovectorPair, one_smul] using
      coordinateExteriorAction_sum_pairs Finset.univ (fun u => e u 0) (fun u => e u 1)
        (fun _ => 1) β n

section CoordinateBasis

variable [FiniteDimensional ℝ E]

/-- A coordinate functional of a finite-dimensional real basis as a covector. -/
def basisContinuousCovector {J : Type*} (b : Module.Basis J ℝ E) (j : J) : Covector (E := E) :=
  (b.coord j).toContinuousLinearMap

private theorem coordinateCovectorPair_apply_basis {J : Type*} [DecidableEq J]
    (b : Module.Basis J ℝ E) (p q u v : J) :
    coordinateCovectorPair (basisContinuousCovector b p) (basisContinuousCovector b q) ![b u, b v] =
      (if (p, q) = (u, v) then 1 else 0) - (if (p, q) = (v, u) then 1 else 0) := by
  rw [coordinateCovectorPair_apply]
  simp only [basisContinuousCovector, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    Module.Basis.repr_self,
    Prod.ext_iff, Finsupp.single_apply, eq_comm (a := p), eq_comm (a := q),
    mul_ite, mul_one, mul_zero, ite_and]
  split_ifs <;> rfl

/-- Every alternating two-form is a linear combination of products of
the covectors dual to a finite basis. -/
theorem coordinateTwoForm_eq_basis_sum {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ E) (η : TwoForm (E := E)) :
    η = ∑ p : J × J, (η ![b p.1, b p.2] / 2) •
      coordinateCovectorPair (basisContinuousCovector b p.1) (basisContinuousCovector b p.2) := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro w _
  let u := w 0
  let v := w 1
  have hVec : (fun i => b (w i)) = ![b u, b v] := by
    funext i
    fin_cases i <;> rfl
  rw [hVec]
  change η ![b u, b v] =
    (∑ p : J × J, (η ![b p.1, b p.2] / 2) •
      coordinateCovectorPair (basisContinuousCovector b p.1) (basisContinuousCovector b p.2)) ![b u, b v]
  have hSwap : η ![b v, b u] = -η ![b u, b v] := by
    have h : ![b v, b u] = ![b u, b v] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact η.toAlternatingMap.map_swap _ Fin.zero_ne_one
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    coordinateCovectorPair_apply_basis, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hSwap]
  ring

private theorem coordinateTwoFormCrossSum_apply_basis (b : Module.Basis (I × Fin 2) ℝ E)
    (η : TwoForm (E := E)) (u v : I × Fin 2) :
    let s : Finset ((I × Fin 2) × (I × Fin 2)) := Finset.univ.filter (fun p => p.1.1 ≠ p.2.1)
    ((∑ p ∈ s, (η ![b p.1, b p.2] / 2) •
      coordinateCovectorPair (basisContinuousCovector b p.1) (basisContinuousCovector b p.2)) :
        TwoForm (E := E)) ![b u, b v] =
      if u.1 ≠ v.1 then η ![b u, b v] else 0 := by
  let q (p : (I × Fin 2) × (I × Fin 2)) := η ![b p.1, b p.2] / 2
  let s : Finset ((I × Fin 2) × (I × Fin 2)) := Finset.univ.filter (fun p => p.1.1 ≠ p.2.1)
  have hSum (p : (I × Fin 2) × (I × Fin 2)) :
      (∑ a ∈ s, q a * (if a = p then 1 else 0)) = if p.1.1 ≠ p.2.1 then q p else 0 := by
    simp [s, mul_ite]
  have hSwap : η ![b v, b u] = -η ![b u, b v] := by
    have h : ![b v, b u] = ![b u, b v] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact η.toAlternatingMap.map_swap _ Fin.zero_ne_one
  change ((∑ p ∈ s, q p • coordinateCovectorPair (basisContinuousCovector b p.1)
    (basisContinuousCovector b p.2)) : TwoForm (E := E)) ![b u, b v] = _
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    coordinateCovectorPair_apply_basis, mul_sub, Finset.sum_sub_distrib, hSum]
  by_cases h : u.1 = v.1
  · simp [h]
  · simp [h, Ne.symm h, q, hSwap]
    ring

private theorem coordinateTwoFormPlaneSum_apply_basis (b : Module.Basis (I × Fin 2) ℝ E)
    (r : I → ℝ) (u v : I × Fin 2) :
    ((∑ i, r i • coordinateCovectorPair (basisContinuousCovector b (i, 0))
        (basisContinuousCovector b (i, 1))) : TwoForm (E := E)) ![b u, b v] =
      if u.1 = v.1 then
        (if u.2 = 0 ∧ v.2 = 1 then r u.1 else 0) - (if v.2 = 0 ∧ u.2 = 1 then r u.1 else 0)
      else 0 := by
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    coordinateCovectorPair_apply_basis, mul_sub, Finset.sum_sub_distrib]
  have hEval (p q : I × Fin 2) (i : I) :
      ((i, (0 : Fin 2)), (i, (1 : Fin 2))) = (p, q) ↔
        i = p.1 ∧ p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 1 := by
    simp only [Prod.ext_iff]
    aesop
  simp_rw [hEval]
  by_cases h : u.1 = v.1
  · by_cases hp : u.2 = 0 ∧ v.2 = 1 <;> by_cases hq : v.2 = 0 ∧ u.2 = 1 <;>
      simp [h, hp, hq, mul_ite]
  · simp [h, Ne.symm h]

/-- An alternating two-form splits into the oriented terms on each
complex plane and the terms involving two different planes. -/
theorem coordinateTwoForm_eq_plane_and_cross_sum (b : Module.Basis (I × Fin 2) ℝ E)
    (η : TwoForm (E := E)) :
    let s : Finset ((I × Fin 2) × (I × Fin 2)) := Finset.univ.filter (fun p => p.1.1 ≠ p.2.1)
    η = (∑ i, η ![b (i, 0), b (i, 1)] • coordinateCovectorPair (basisContinuousCovector b (i, 0))
        (basisContinuousCovector b (i, 1))) +
      ∑ p ∈ s, (η ![b p.1, b p.2] / 2) •
        coordinateCovectorPair (basisContinuousCovector b p.1) (basisContinuousCovector b p.2) := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro w hw
  let u := w 0
  let v := w 1
  have hVec : (fun i => b (w i)) = ![b u, b v] := by
    funext i
    fin_cases i <;> rfl
  rw [hVec]
  let P := ∑ i, η ![b (i, 0), b (i, 1)] • coordinateCovectorPair
    (basisContinuousCovector b (i, 0)) (basisContinuousCovector b (i, 1))
  let Q := ∑ p ∈ (Finset.univ.filter (fun p : (I × Fin 2) × (I × Fin 2) => p.1.1 ≠ p.2.1)),
    (η ![b p.1, b p.2] / 2) • coordinateCovectorPair
      (basisContinuousCovector b p.1) (basisContinuousCovector b p.2)
  change η ![b u, b v] = (P + Q) ![b u, b v]
  simp only [P, Q, ContinuousAlternatingMap.add_apply]
  rw [coordinateTwoFormPlaneSum_apply_basis, coordinateTwoFormCrossSum_apply_basis]
  by_cases h : u.1 = v.1
  · simp only [h, ite_true, ne_eq, not_true_eq_false, ite_false, add_zero]
    have hNe : u ≠ v := fun hEq => Fin.zero_ne_one (hw hEq)
    rcases u with ⟨i, p⟩
    rcases v with ⟨j, q⟩
    change i = j at h
    subst j
    fin_cases p <;> fin_cases q <;> simp_all
    have hSwap : ![b (i, 1), b (i, 0)] = ![b (i, 0), b (i, 1)] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext a
      fin_cases a <;> rfl
    rw [hSwap]
    exact η.toAlternatingMap.map_swap _ Fin.zero_ne_one
  · simp [h]

/-- The mixed wedge identity holds for actual alternating forms once their
coefficients are given in a real basis arranged in orthonormal complex planes.
Only the same-plane coefficients of the Ricci form enter the trace. -/
theorem kahlerCoordinateScalar_wedge_identity_of_basis [Nonempty I] (k : ℕ)
    (hDim : Fintype.card I = k + 1)
    (b : Module.Basis (I × Fin 2) ℝ E) (η ρ : TwoForm (E := E))
    (R : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hJ : ∀ i : I, R (i, 0) (i, 0) = R (i, 1) (i, 1))
    (hηPlane : ∀ i : I, η ![b (i, 0), b (i, 1)] = 1)
    (hηCross : ∀ u v : I × Fin 2, u.1 ≠ v.1 → η ![b u, b v] = 0)
    (hρPlane : ∀ i : I, ρ ![b (i, 0), b (i, 1)] = R (i, 1) (i, 1)) :
    (k + 1) • coordinateWedgeTwo ρ (coordinateTwoFormPower η k) =
      (R.trace / 2) • coordinateTwoFormPower η (k + 1) := by
  let s : Finset ((I × Fin 2) × (I × Fin 2)) := Finset.univ.filter (fun p => p.1.1 ≠ p.2.1)
  let e (i : I) (j : Fin 2) := basisContinuousCovector b (i, j)
  have hZero : (∑ p ∈ s, (η ![b p.1, b p.2] / 2) •
      coordinateCovectorPair (e p.1.1 p.1.2) (e p.2.1 p.2.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hηCross p.1 p.2 (Finset.mem_filter.mp hp).2, zero_div, zero_smul]
  have hηEq : η = ∑ i, coordinateCovectorPair (e i 0) (e i 1) := by
    have h := coordinateTwoForm_eq_plane_and_cross_sum b η
    change η = (∑ i, η ![b (i, 0), b (i, 1)] • coordinateCovectorPair (e i 0) (e i 1)) +
      ∑ p ∈ s, (η ![b p.1, b p.2] / 2) • coordinateCovectorPair (e p.1.1 p.1.2) (e p.2.1 p.2.2) at h
    simpa only [hηPlane, one_smul, hZero, add_zero] using h
  have hρEq := coordinateTwoForm_eq_plane_and_cross_sum b ρ
  simp only [hρPlane] at hρEq
  rw [hηEq, hρEq]
  exact kahlerCoordinateScalar_wedge_identity s k hDim e R hJ
    (fun p => p.1.1) (fun p => p.2.1) (fun p => p.1.2) (fun p => p.2.2)
    (fun p => ρ ![b p.1, b p.2] / 2) (fun _ hp => (Finset.mem_filter.mp hp).2)

end CoordinateBasis

end

end Uniruledness.AbelianCover
