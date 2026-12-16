import Uniruledness.AbelianCover.MorseTaylorMatrix
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The cubic birth-death height creates or removes a pair of
critical points; its transverse quadratic signs stay fixed. -/

namespace Uniruledness.AbelianCover

open Function Matrix Set
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev V := Option ι → ℝ

/-- A cubic direction and a diagonal quadratic transverse height. -/
def birthDeathHeight (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) : ℝ :=
  (1 / 3 : ℝ) * (x none) ^ 3 - τ * x none + ∑ i, s i * (x (some i)) ^ 2

private def birthDeathDerivative (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) :
    V (ι := ι) →L[ℝ] ℝ :=
  ((x none) ^ 2 - τ) • ContinuousLinearMap.proj none +
    ∑ i : ι, ((2 * s i) * x (some i)) • ContinuousLinearMap.proj (some i)

set_option maxHeartbeats 2600000 in
private theorem hasFDerivAt_birthDeathHeight (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) :
    HasFDerivAt (birthDeathHeight s τ) (birthDeathDerivative s τ x) x := by
  let L (i : Option ι) : V (ι := ι) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h₀ := (((L none).hasFDerivAt (x := x)).pow 3).const_mul (1 / 3 : ℝ)
  have hFirst := h₀.sub (((L none).hasFDerivAt (x := x)).const_mul τ)
  have hTerm (i : ι) :
      HasFDerivAt (fun y : V (ι := ι) => s i * (y (some i)) ^ 2)
        (((2 * s i) * x (some i)) • L (some i)) x := by
    have h := (((L (some i)).hasFDerivAt (x := x)).pow 2).const_mul (s i)
    have he : s i • ((2 : ℕ) • (L (some i) x) ^ (2 - 1)) • L (some i) =
        ((2 * s i) * x (some i)) • L (some i) := by
      apply ContinuousLinearMap.ext
      intro y
      simp [L]
      ring
    exact he ▸ h
  have hTail := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hTerm i)
  have hD := hFirst.add hTail
  have hFun : ((fun y : V (ι := ι) => 1 / 3 * (L none y) ^ 3) - (fun y => τ * L none y)) +
      (∑ i : ι, fun y : V (ι := ι) => s i * y (some i) ^ 2) = birthDeathHeight s τ := by
    funext y
    simp [birthDeathHeight, L]
  have hMap : (1 / 3 : ℝ) • ((3 : ℕ) • (L none x) ^ (3 - 1)) • L none - τ • L none +
      (∑ i : ι, (2 * s i * x (some i)) • L (some i)) = birthDeathDerivative s τ x := by
    apply ContinuousLinearMap.ext
    intro y
    simp [birthDeathDerivative, L]
    ring
  rw [hFun, hMap] at hD
  exact hD

/-- The critical equations split into one scalar quadratic
equation and the vanishing of transverse coordinates. -/
theorem fderiv_birthDeathHeight_eq_zero_iff
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) (τ : ℝ) (x : V (ι := ι)) :
    fderiv ℝ (birthDeathHeight s τ) x = 0 ↔ (x none) ^ 2 = τ ∧ ∀ i, x (some i) = 0 := by
  rw [(hasFDerivAt_birthDeathHeight s τ x).fderiv]
  constructor
  · intro h
    have hNone := congrArg (fun L : V (ι := ι) →L[ℝ] ℝ => L (Pi.single none 1)) h
    have hFirst : (x none) ^ 2 = τ := by
      simpa [birthDeathDerivative, sub_eq_zero] using hNone
    refine ⟨hFirst, ?_⟩
    intro i
    have hSome := congrArg (fun L : V (ι := ι) →L[ℝ] ℝ => L (Pi.single (some i) 1)) h
    have hz : ((2 * s i) * x (some i)) = 0 := by
      simpa [birthDeathDerivative, Finset.sum_ite_eq, Pi.single_apply] using hSome
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero (hs i))
  · rintro ⟨hNone, hSome⟩
    simp [birthDeathDerivative, hNone, hSome]

/-- Below the birth-death parameter there is no critical point. -/
theorem birthDeathHeight_regular_of_neg_parameter
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) {τ : ℝ} (hτ : τ < 0) (x : V (ι := ι)) :
    fderiv ℝ (birthDeathHeight s τ) x ≠ 0 := by
  intro h
  have he := ((fderiv_birthDeathHeight_eq_zero_iff s hs τ x).mp h).1
  exact hτ.not_ge (he ▸ sq_nonneg (x none))

/-- Above the birth-death parameter there are exactly two
critical points, in the two directions of the cubic axis. -/
theorem birthDeathHeight_critical_points_of_pos_parameter
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    {x | fderiv ℝ (birthDeathHeight s τ) x = 0} =
      {Pi.single none (Real.sqrt τ), Pi.single none (-Real.sqrt τ)} := by
  ext x
  rw [mem_ofPred_eq, fderiv_birthDeathHeight_eq_zero_iff s hs]
  constructor
  · rintro ⟨h₀, h₁⟩
    have hx : x none = Real.sqrt τ ∨ x none = -Real.sqrt τ := by
      have h := Real.sq_sqrt hτ.le
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (h₀.trans h.symm)
    rcases hx with h | h
    · left
      funext i
      cases i <;> simp [h, h₁, Pi.single_apply]
    · right
      funext i
      cases i <;> simp [h, h₁, Pi.single_apply]
  · rintro (rfl | rfl) <;> simp [Pi.single_apply, Real.sq_sqrt hτ.le]

set_option maxHeartbeats 2600000 in
private theorem secondFDeriv_birthDeathHeight_apply
    (s : ι → ℝ) (τ : ℝ) (x u v : V (ι := ι)) :
    fderiv ℝ (fderiv ℝ (birthDeathHeight s τ)) x u v =
      2 * x none * u none * v none + ∑ i : ι, 2 * s i * u (some i) * v (some i) := by
  let L (i : Option ι) : V (ι := ι) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hNone := ((((L none).hasFDerivAt (x := x)).pow 2).sub_const τ).smul_const (L none)
  have hSome (i : ι) :=
    (((L (some i)).hasFDerivAt (x := x)).const_mul (2 * s i)).smul_const (L (some i))
  have hTail := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hSome i)
  have hD := hNone.add hTail
  have hFirst : fderiv ℝ (birthDeathHeight s τ) = birthDeathDerivative s τ :=
    funext fun y => (hasFDerivAt_birthDeathHeight s τ y).fderiv
  have hFun : (fun y : V (ι := ι) => ((L none y) ^ 2 - τ) • L none) +
      (∑ i : ι, fun y : V (ι := ι) => (2 * s i * L (some i) y) • L (some i)) =
      birthDeathDerivative s τ := by
    funext y
    simp [birthDeathDerivative, L]
  rw [hFun] at hD
  rw [hFirst, hD.fderiv]
  simp [L, mul_assoc]

/-- The Hessian of the birth-death height is diagonal. Only its
coefficient in the cubic direction varies with the critical point. -/
theorem morseHessianMatrix_birthDeathHeight (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) :
    morseHessianMatrix (birthDeathHeight s τ) x =
      Matrix.diagonal (fun i => i.elim (2 * x none) (fun j => 2 * s j)) := by
  ext i j
  change fderiv ℝ (fderiv ℝ (birthDeathHeight s τ)) x (Pi.single i 1) (Pi.single j 1) = _
  rw [secondFDeriv_birthDeathHeight_apply]
  cases i <;> cases j <;> simp [Matrix.diagonal_apply, Pi.single_apply, Finset.sum_ite_eq]
  split_ifs <;> simp_all

/-- When the parameter is positive, the two critical points are
nondegenerate if the transverse quadratic form is nondegenerate. -/
theorem isUnit_birthDeathHeight_hessian_of_pos_parameter
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : V (ι := ι))
    (hx : fderiv ℝ (birthDeathHeight s τ) x = 0) :
    IsUnit (morseHessianMatrix (birthDeathHeight s τ) x).det := by
  have h := ((fderiv_birthDeathHeight_eq_zero_iff s hs τ x).mp hx).1
  have hn : x none ≠ 0 := fun hz => hτ.ne' (by simpa [hz] using h.symm)
  rw [morseHessianMatrix_birthDeathHeight, Matrix.det_diagonal]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases i with
  | none => exact mul_ne_zero two_ne_zero hn
  | some i => exact mul_ne_zero two_ne_zero (hs i)

private abbrev NegativeTransverse (s : ι → ℝ) := {i : ι // s i < 0}
private abbrev NegativeDiagonal (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) :=
  {i : Option ι // morseHessianMatrix (birthDeathHeight s τ) x i i < 0}

private theorem negativeDiagonal_iff (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) (i : Option ι) :
    morseHessianMatrix (birthDeathHeight s τ) x i i < 0 ↔ i.elim (x none < 0) (fun j => s j < 0) := by
  rw [morseHessianMatrix_birthDeathHeight, Matrix.diagonal_apply_eq]
  cases i <;> simp only [Option.elim] <;> constructor <;> intro h <;> linarith

/-- At a point on the positive side of the cubic axis the
negative diagonal directions are precisely the negative
transverse directions. -/
theorem birthDeathHeight_negative_directions_of_pos_axis
    (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) (hx : 0 < x none) :
    Fintype.card (NegativeDiagonal s τ x) = Fintype.card (NegativeTransverse s) := by
  classical
  have hNone (h : none ∈ {i | morseHessianMatrix (birthDeathHeight s τ) x i i < 0}) : False :=
    (not_lt_of_ge hx.le) ((negativeDiagonal_iff s τ x none).mp h)
  let e : NegativeDiagonal s τ x ≃ NegativeTransverse s :=
    { toFun := fun i => match i with
        | ⟨none, h⟩ => False.elim (hNone h)
        | ⟨some j, h⟩ => ⟨j, (negativeDiagonal_iff s τ x (some j)).mp h⟩
      invFun := fun j => ⟨some j.val, (negativeDiagonal_iff s τ x (some j.val)).mpr j.property⟩
      left_inv := by
        rintro ⟨_ | j, h⟩
        · exact (hNone h).elim
        · rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

/-- On the negative side of the cubic axis the Hessian has one
additional negative diagonal direction. -/
theorem birthDeathHeight_negative_directions_of_neg_axis
    (s : ι → ℝ) (τ : ℝ) (x : V (ι := ι)) (hx : x none < 0) :
    Fintype.card (NegativeDiagonal s τ x) = Fintype.card (NegativeTransverse s) + 1 := by
  classical
  let e : NegativeDiagonal s τ x ≃ Option (NegativeTransverse s) :=
    { toFun := fun i => match i with
        | ⟨none, _⟩ => none
        | ⟨some j, h⟩ => some ⟨j, (negativeDiagonal_iff s τ x (some j)).mp h⟩
      invFun := fun j => match j with
        | none => ⟨none, (negativeDiagonal_iff s τ x none).mpr hx⟩
        | some j => ⟨some j.val, (negativeDiagonal_iff s τ x (some j.val)).mpr j.property⟩
      left_inv := fun ⟨i, _⟩ => by cases i <;> rfl
      right_inv := fun i => by cases i <;> rfl }
  exact (Fintype.card_congr e).trans Fintype.card_option

end

end Uniruledness.AbelianCover
