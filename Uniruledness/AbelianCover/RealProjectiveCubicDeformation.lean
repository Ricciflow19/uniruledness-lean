import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A homogeneous deformation of real projective cubing to the identity
-/

namespace Uniruledness.AbelianCover

open Set
open scoped BigOperators ContDiff

noncomputable section

variable {I : Type*} [Fintype I]

local notation "V" => (I → ℝ)

/-- The squared Euclidean size in the homogeneous real coordinates. -/
def realHomogeneousNormSq (x : V) : ℝ := ∑ i, x i ^ 2

theorem realHomogeneousNormSq_nonneg (x : V) : 0 ≤ realHomogeneousNormSq x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem realHomogeneousNormSq_pos {x : V} (hx : x ≠ 0) : 0 < realHomogeneousNormSq x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Cubing at parameter zero, and radial multiplication at parameter
one; all maps in between are homogeneous of degree three. -/
def realHomogeneousCubicDeformation (t : ℝ) (x : V) : V :=
  fun i => (1 - t) * x i ^ 3 + t * realHomogeneousNormSq x * x i

@[simp] theorem realHomogeneousCubicDeformation_zero (x : V) :
    realHomogeneousCubicDeformation 0 x = fun i => x i ^ 3 := by
  funext i
  simp [realHomogeneousCubicDeformation]

@[simp] theorem realHomogeneousCubicDeformation_one (x : V) :
    realHomogeneousCubicDeformation 1 x = realHomogeneousNormSq x • x := by
  funext i
  simp [realHomogeneousCubicDeformation]

theorem realHomogeneousCubicDeformation_smul (t a : ℝ) (x : V) :
    realHomogeneousCubicDeformation t (a • x) = a ^ 3 • realHomogeneousCubicDeformation t x := by
  have hR : realHomogeneousNormSq (a • x) = a ^ 2 * realHomogeneousNormSq x := by
    simp only [realHomogeneousNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  funext i
  simp only [realHomogeneousCubicDeformation, hR, Pi.smul_apply, smul_eq_mul]
  ring

/-- The deformation does not change which homogeneous coordinates are zero. -/
theorem realHomogeneousCubicDeformation_apply_eq_zero_iff (t : ℝ) (ht : t ∈ Icc 0 1)
    (x : V) (i : I) : realHomogeneousCubicDeformation t x i = 0 ↔ x i = 0 := by
  have hCoeff : realHomogeneousCubicDeformation t x i =
      ((1 - t) * x i ^ 2 + t * realHomogeneousNormSq x) * x i := by
    unfold realHomogeneousCubicDeformation
    ring
  rw [hCoeff]
  constructor
  · intro h
    by_contra hNZ
    have hR : 0 < realHomogeneousNormSq x := realHomogeneousNormSq_pos (fun h => hNZ (congrFun h i))
    have hPos : 0 < (1 - t) * x i ^ 2 + t * realHomogeneousNormSq x := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]
        simpa using sq_pos_of_ne_zero hNZ
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)) (mul_pos h hR)
    exact (mul_ne_zero hPos.ne' hNZ) h
  · intro h
    rw [h, mul_zero]

theorem realHomogeneousCubicDeformation_ne_zero (t : ℝ) (ht : t ∈ Icc 0 1)
    (x : V) (hx : x ≠ 0) : realHomogeneousCubicDeformation t x ≠ 0 := by
  intro h
  apply hx
  funext i
  exact (realHomogeneousCubicDeformation_apply_eq_zero_iff t ht x i).mp (congrFun h i)

/-- The homogeneous deformation is polynomial and smooth jointly in its parameter and coordinates. -/
theorem realHomogeneousCubicDeformation_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × V => realHomogeneousCubicDeformation p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold realHomogeneousCubicDeformation realHomogeneousNormSq
  fun_prop

private def homogeneousDot (x : V) : V →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

private theorem homogeneousDot_apply (x w : V) : homogeneousDot x w = ∑ i, x i * w i := by
  simp [homogeneousDot, smul_eq_mul]

/-- The differential of the homogeneous real cubic interpolation. -/
def realHomogeneousCubicDeformationDerivative (t : ℝ) (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i =>
    (3 * (1 - t) * x i ^ 2 + t * realHomogeneousNormSq x) • ContinuousLinearMap.proj i +
      (2 * t * x i) • homogeneousDot x

theorem realHomogeneousCubicDeformationDerivative_apply (t : ℝ) (x w : V) (i : I) :
    realHomogeneousCubicDeformationDerivative t x w i =
      (3 * (1 - t) * x i ^ 2 + t * realHomogeneousNormSq x) * w i +
        (2 * t * x i) * (∑ k, x k * w k) := by
  simp [realHomogeneousCubicDeformationDerivative, homogeneousDot_apply, smul_eq_mul]

private theorem realHomogeneousNormSq_hasFDerivAt (x : V) :
    HasFDerivAt realHomogeneousNormSq ((2 : ℝ) • homogeneousDot x) x := by
  let P (i : I) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i : I) : HasFDerivAt (fun y : V => y i ^ 2) ((2 * x i) • P i) x := by
    simpa [P] using ((P i).hasFDerivAt (x := x)).pow 2
  change HasFDerivAt (fun y => ∑ i, y i ^ 2) _ x
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [P, homogeneousDot_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The real homogeneous polynomial has the indicated Jacobian. -/
theorem realHomogeneousCubicDeformation_hasFDerivAt (t : ℝ) (x : V) :
    HasFDerivAt (realHomogeneousCubicDeformation t) (realHomogeneousCubicDeformationDerivative t x) x := by
  unfold realHomogeneousCubicDeformation realHomogeneousCubicDeformationDerivative
  rw [hasFDerivAt_pi]
  intro i
  let P : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hP := P.hasFDerivAt (x := x)
  have hN := realHomogeneousNormSq_hasFDerivAt x
  have h := ((hP.pow 3).const_mul (1 - t)).add ((hN.mul hP).const_mul t)
  convert h using 1
  · funext y
    change (1 - t) * y i ^ 3 + t * realHomogeneousNormSq y * y i =
      (1 - t) * y i ^ 3 + t * (realHomogeneousNormSq y * y i)
    ring
  · apply ContinuousLinearMap.ext
    intro w
    simp [homogeneousDot_apply, P, smul_eq_mul]
    ring

/-- The radial vector is multiplied according to Euler's identity for
a homogeneous polynomial of degree three. -/
theorem realHomogeneousCubicDeformationDerivative_radial (t : ℝ) (x : V) :
    realHomogeneousCubicDeformationDerivative t x x = (3 : ℝ) • realHomogeneousCubicDeformation t x := by
  funext i
  rw [realHomogeneousCubicDeformationDerivative_apply]
  simp only [realHomogeneousCubicDeformation, Pi.smul_apply, smul_eq_mul]
  have h : (∑ k, x k * x k) = realHomogeneousNormSq x := by simp [realHomogeneousNormSq, pow_two]
  rw [h]
  ring

/-- For every positive interpolation parameter the homogeneous Jacobian
is positive definite away from the origin. -/
theorem realHomogeneousCubicDeformationDerivative_positive (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (x w : V) (hx : x ≠ 0) (hw : w ≠ 0) :
    0 < ∑ i, w i * realHomogeneousCubicDeformationDerivative t x w i := by
  let R := realHomogeneousNormSq x
  let C := ∑ k, x k * w k
  have hR : 0 < R := realHomogeneousNormSq_pos hx
  have hW : 0 < realHomogeneousNormSq w := realHomogeneousNormSq_pos hw
  have hEq : (∑ i, w i * realHomogeneousCubicDeformationDerivative t x w i) =
      (∑ i, 3 * (1 - t) * x i ^ 2 * w i ^ 2) + t * R * realHomogeneousNormSq w + 2 * t * C ^ 2 := by
    calc
      _ = ∑ i, (3 * (1 - t) * x i ^ 2 * w i ^ 2 + t * R * w i ^ 2 +
          (2 * t * C) * (x i * w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [realHomogeneousCubicDeformationDerivative_apply]
        dsimp [R, C]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (∑ i, 3 * (1 - t) * x i ^ 2 * w i ^ 2) + t * R * realHomogeneousNormSq w +
          2 * t * C * C = _
        ring
  rw [hEq]
  have hA : 0 ≤ ∑ i, 3 * (1 - t) * x i ^ 2 * w i ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hA (mul_pos (mul_pos ht hR) hW)) (by positivity)

/-- At positive interpolation parameters the homogeneous derivative is invertible at each nonzero vector. -/
theorem realHomogeneousCubicDeformationDerivative_injective (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (x : V) (hx : x ≠ 0) : Function.Injective (realHomogeneousCubicDeformationDerivative t x) := by
  apply (realHomogeneousCubicDeformationDerivative t x).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  by_contra h
  have hPos := realHomogeneousCubicDeformationDerivative_positive t ht ht' x w hx h
  change realHomogeneousCubicDeformationDerivative t x w = 0 at hw
  rw [hw] at hPos
  simp at hPos

end

end Uniruledness.AbelianCover
