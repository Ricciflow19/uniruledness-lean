import Uniruledness.AbelianCover.RealProjectiveCubicMap
import Uniruledness.AbelianCover.RadialQuadraticCalculus

/-!
# Nonsingularity of the real projective cubic deformation away from parameter zero
-/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev J (i : I) := {j : I // j ≠ i}
local notation "R" => (I → ℝ)

/-- The projective deformation written in the affine chart with pivot `i`. -/
def realProjectiveAffineCubic (i : I) (t : ℝ) (u : J i → ℝ) : J i → ℝ :=
  fun j => realHomogeneousCubicDeformation t (realProjectiveChartVector i u) j.val /
    realHomogeneousCubicDeformation t (realProjectiveChartVector i u) i

theorem realProjectiveAffineCubic_pivot_ne_zero (i : I) (t : ℝ) (ht : t ∈ Icc 0 1)
    (u : J i → ℝ) : realHomogeneousCubicDeformation t (realProjectiveChartVector i u) i ≠ 0 := by
  intro h
  have h' := (realHomogeneousCubicDeformation_apply_eq_zero_iff t ht _ i).mp h
  simp at h'

/-- The normalized affine formula agrees with the global projective map. -/
theorem realProjectiveCubicMap_coordinateMap (i : I) (t : Icc (0 : ℝ) 1) (u : J i → ℝ) :
    realProjectiveCubicMap t (realProjectiveCoordinateMap i u) =
      realProjectiveCoordinateMap i (realProjectiveAffineCubic i t.val u) := by
  unfold realProjectiveCoordinateMap
  rw [realProjectiveCubicMap_rep]
  exact realProjectivePoint_normalize _ _ i (realProjectiveAffineCubic_pivot_ne_zero i t.val t.property u)

@[simp] theorem realProjectiveAffineCubic_zero (i : I) (u : J i → ℝ) :
    realProjectiveAffineCubic i 0 u = fun j => u j ^ 3 := by
  funext j
  simp [realProjectiveAffineCubic, realProjectiveChartVector, j.property]

@[simp] theorem realProjectiveAffineCubic_one (i : I) (u : J i → ℝ) :
    realProjectiveAffineCubic i 1 u = u := by
  have h := realHomogeneousNormSq_pos (realProjectiveChartVector_ne_zero i u)
  funext j
  simp [realProjectiveAffineCubic, realHomogeneousCubicDeformation_one, realProjectiveChartVector, j.property, h.ne']

/-- The linear part of the affine homogeneous coordinate vector has zero pivot. -/
def realProjectiveChartLiftL (i : I) : (J i → ℝ) →L[ℝ] R :=
  ContinuousLinearMap.pi fun k => if h : k = i then 0 else ContinuousLinearMap.proj ⟨k, h⟩

omit [Fintype I] in
@[simp] theorem realProjectiveChartLiftL_pivot (i : I) (w : J i → ℝ) :
    realProjectiveChartLiftL i w i = 0 := by simp [realProjectiveChartLiftL]

omit [Fintype I] in
@[simp] theorem realProjectiveChartLiftL_coordinate (i : I) (w : J i → ℝ) (j : J i) :
    realProjectiveChartLiftL i w j.val = w j := by simp [realProjectiveChartLiftL, j.property]

private theorem realProjectiveChartVector_hasFDerivAt (i : I) (u : J i → ℝ) :
    HasFDerivAt (realProjectiveChartVector i) (realProjectiveChartLiftL i) u := by
  have h := (realProjectiveChartLiftL i).hasFDerivAt (x := u).add (hasFDerivAt_const (c := Pi.single i 1) u)
  simp only [add_zero] at h
  convert h using 1
  funext w k
  by_cases hk : k = i <;> simp [realProjectiveChartVector, realProjectiveChartLiftL, hk]

private theorem realProjectiveChartVector_contDiff (i : I) : ContDiff ℝ ∞ (realProjectiveChartVector i) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hk : k = i
  · simpa [realProjectiveChartVector, hk] using (contDiff_const : ContDiff ℝ ∞ (fun _ : J i → ℝ => (1 : ℝ)))
  · simp only [realProjectiveChartVector, dite_eq_right hk]
    exact (ContinuousLinearMap.proj (⟨k, hk⟩ : J i) : (J i → ℝ) →L[ℝ] ℝ).contDiff

set_option maxHeartbeats 4000000 in
/-- The affine formula is smooth jointly in the parameter and normalized coordinates on the interval. -/
theorem realProjectiveAffineCubic_contDiffAt (i : I) (t : ℝ) (ht : t ∈ Icc 0 1) (u : J i → ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (J i → ℝ) => realProjectiveAffineCubic i p.1 p.2) (t, u) := by
  let B (p : ℝ × (J i → ℝ)) := realHomogeneousCubicDeformation p.1 (realProjectiveChartVector i p.2)
  have hB : ContDiff ℝ ∞ B := realHomogeneousCubicDeformation_contDiff.comp
    (contDiff_fst.prodMk ((realProjectiveChartVector_contDiff i).comp contDiff_snd))
  apply contDiffAt_pi.mpr
  intro j
  have hF (k : I) : ContDiffAt ℝ ∞ (fun p => B p k) (t, u) :=
    (ContinuousLinearMap.proj k : R →L[ℝ] ℝ).contDiff.contDiffAt.comp (t, u) hB.contDiffAt
  exact (hF j.val).div (hF i) (realProjectiveAffineCubic_pivot_ne_zero i t ht u)

/-- The affine differential, obtained by differentiating the homogeneous map and dividing by its pivot. -/
def realProjectiveAffineCubicDerivative (i : I) (t : ℝ) (u : J i → ℝ) : (J i → ℝ) →L[ℝ] (J i → ℝ) :=
  let x := realProjectiveChartVector i u
  let b := realHomogeneousCubicDeformation t x
  let M := (realHomogeneousCubicDeformationDerivative t x).comp (realProjectiveChartLiftL i)
  ContinuousLinearMap.pi fun j =>
    (b i)⁻¹ • ((ContinuousLinearMap.proj j.val).comp M) +
    (b j.val * (-(b i ^ 2)⁻¹)) • ((ContinuousLinearMap.proj i).comp M)

private theorem realProjectiveAffineCubicDerivative_apply (i : I) (t : ℝ) (u w : J i → ℝ) (j : J i) :
    realProjectiveAffineCubicDerivative i t u w j =
      let x := realProjectiveChartVector i u
      let b := realHomogeneousCubicDeformation t x
      let v := realHomogeneousCubicDeformationDerivative t x (realProjectiveChartLiftL i w)
      (b i)⁻¹ * v j.val + (b j.val * (-(b i ^ 2)⁻¹)) * v i := by
  simp [realProjectiveAffineCubicDerivative, smul_eq_mul]

/-- The quotient rule for the affine projective interpolation. -/
theorem realProjectiveAffineCubic_hasFDerivAt (i : I) (t : ℝ) (ht : t ∈ Icc 0 1) (u : J i → ℝ) :
    HasFDerivAt (realProjectiveAffineCubic i t) (realProjectiveAffineCubicDerivative i t u) u := by
  let x := realProjectiveChartVector i u
  let b := realHomogeneousCubicDeformation t x
  let M := (realHomogeneousCubicDeformationDerivative t x).comp (realProjectiveChartLiftL i)
  have hB := (realHomogeneousCubicDeformation_hasFDerivAt t x).comp u (realProjectiveChartVector_hasFDerivAt i u)
  have h (k : I) := (ContinuousLinearMap.proj k : R →L[ℝ] ℝ).hasFDerivAt.comp u hB
  unfold realProjectiveAffineCubic realProjectiveAffineCubicDerivative
  rw [hasFDerivAt_pi]
  intro j
  exact realHasFDerivAt_quotient (h j.val) (h i) (realProjectiveAffineCubic_pivot_ne_zero i t ht u)

set_option maxHeartbeats 4000000 in
/-- For every positive interpolation parameter the affine projective
Jacobian is injective; the radial kernel has already been removed by normalizing the pivot. -/
theorem realProjectiveAffineCubicDerivative_injective (i : I) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (u : J i → ℝ) : Function.Injective (realProjectiveAffineCubicDerivative i t u) := by
  let x := realProjectiveChartVector i u
  let b := realHomogeneousCubicDeformation t x
  let M := realHomogeneousCubicDeformationDerivative t x
  let L := realProjectiveChartLiftL i
  have hb : b i ≠ 0 := realProjectiveAffineCubic_pivot_ne_zero i t ⟨ht.le, ht'⟩ u
  have hM := realHomogeneousCubicDeformationDerivative_injective t ht ht' x (realProjectiveChartVector_ne_zero i u)
  apply (realProjectiveAffineCubicDerivative i t u).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  let v := M (L w)
  let a := v i / b i
  have hRad : v = a • b := by
    funext k
    change v k = a * b k
    by_cases hk : k = i
    · subst k
      exact (div_mul_cancel₀ _ hb).symm
    · have h := congrFun hw ⟨k, hk⟩
      change realProjectiveAffineCubicDerivative i t u w ⟨k, hk⟩ = 0 at h
      rw [realProjectiveAffineCubicDerivative_apply] at h
      change (b i)⁻¹ * v k + (b k * (-(b i ^ 2)⁻¹)) * v i = 0 at h
      change v k = v i / b i * b k
      field_simp [hb] at h ⊢
      linear_combination h
  have hEuler : M x = (3 : ℝ) • b := realHomogeneousCubicDeformationDerivative_radial t x
  have hLift : L w = (a / 3 : ℝ) • x := by
    apply hM
    rw [map_smul, hEuler, smul_smul, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact hRad
  have ha : a = 0 := by
    have h := congrFun hLift i
    change realProjectiveChartLiftL i w i = (a / 3) * realProjectiveChartVector i u i at h
    simp at h
    linarith
  have hzero : L w = 0 := by rw [hLift, ha, zero_div, zero_smul]
  funext j
  have h := congrFun hzero j.val
  simpa [L] using h

end

end Uniruledness.AbelianCover
