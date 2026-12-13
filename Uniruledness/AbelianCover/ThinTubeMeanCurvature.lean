import Uniruledness.AbelianCover.AnalyticDeterminantDerivative
import Uniruledness.AbelianCover.CollarCoordinateConnection
import Uniruledness.AbelianCover.ThinTubeSliceCoordinates

/-!
# Mean curvature of the slices of a thin coordinate tube
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V := I ⊕ J → ℝ
private abbrev Ang := ℝ → V (I := I) (J := J) → Matrix I I ℝ
private abbrev Mix := ℝ → V (I := I) (J := J) → Matrix I J ℝ
private abbrev Tan := ℝ → V (I := I) (J := J) → Matrix J J ℝ

private def thinTubeUnitAngularMatrix (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (r : ℝ) (q : V (I := I) (J := J)) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks (A r q) (r • C r q) (r • (C r q)ᵀ) (B r q)

/-- The determinant density with the radial angular factor removed. -/
def thinTubeSliceRegularDeterminant (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (r : ℝ) (q : V (I := I) (J := J)) : ℝ :=
  (thinTubeUnitAngularMatrix A C B r q).det

theorem thinTubeSliceRegularDeterminant_zero (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (q : V (I := I) (J := J)) :
    thinTubeSliceRegularDeterminant A C B 0 q = (A 0 q).det * (B 0 q).det := by
  simp only [thinTubeSliceRegularDeterminant, thinTubeUnitAngularMatrix, zero_smul, Matrix.det_fromBlocks_zero₂₁]

/-- The slice determinant factors as `r^(2k)` times the regular
determinant, where `k` is the angular dimension. -/
theorem thinTubeSliceMetric_det (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (r : ℝ) (q : V (I := I) (J := J)) :
    (thinTubeSliceMetric A C B r q).det = r^(2 * Fintype.card I) * thinTubeSliceRegularDeterminant A C B r q := by
  let d : V (I := I) (J := J) := Sum.elim (fun _ => r) (fun _ => 1)
  let D := diagonal d
  let G := thinTubeUnitAngularMatrix A C B r q
  have hG : thinTubeSliceMetric A C B r q = D * G * D := by
    ext (i | i) (j | j) <;>
      simp [D, d, G, thinTubeSliceMetric, thinTubeUnitAngularMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, pow_two] <;>
      ring
  have hD : D.det = r^Fintype.card I := by
    simp [D, d, Matrix.det_diagonal, Fintype.prod_sum_type]
  rw [hG, Matrix.det_mul, Matrix.det_mul, hD, mul_comm 2, pow_mul, pow_two]
  change r ^ Fintype.card I * G.det * r ^ Fintype.card I = r ^ Fintype.card I * r ^ Fintype.card I * G.det
  ring

private theorem mul_deriv_pow (r : ℝ) (m : ℕ) :
    r * deriv (fun s : ℝ => s^m) r = (m : ℝ) * r^m := by
  cases m with
  | zero => simp
  | succ m => rw [deriv_pow_field, Nat.succ_sub_one, pow_succ]; ring

set_option maxHeartbeats 2100000 in
/-- Radius times the trace of the shape operator has a regular
extension obtained from the regular slice determinant. -/
theorem thinTubeShapeTrace_mul_eq (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (r : ℝ) (q : V (I := I) (J := J)) (hr : r ≠ 0)
    (hDiff : ∀ i j, DifferentiableAt ℝ (fun t => thinTubeSliceMetric A C B t q i j) r)
    (hF : DifferentiableAt ℝ (fun t => thinTubeSliceRegularDeterminant A C B t q) r)
    (hF₀ : thinTubeSliceRegularDeterminant A C B r q ≠ 0) :
    r * (collarShapeOperator (thinTubeSliceMetric A C B) r q).trace =
      (Fintype.card I : ℝ) + r / 2 * (deriv (fun t => thinTubeSliceRegularDeterminant A C B t q) r /
        thinTubeSliceRegularDeterminant A C B r q) := by
  let h := thinTubeSliceMetric A C B
  let F (t : ℝ) := thinTubeSliceRegularDeterminant A C B t q
  let m := 2 * Fintype.card I
  let τ := ((h r q)⁻¹ * collarSliceMetricDerivative h r q).trace
  have hDet : (fun t => (h t q).det) = fun t => t^m * F t := funext fun t => thinTubeSliceMetric_det A C B t q
  have hNZ : IsUnit (h r q).det := by
    change IsUnit ((fun t => (h t q).det) r)
    rw [hDet]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hr) hF₀)
  have hJ : deriv (fun t => (h t q).det) r = (h r q).det * τ :=
    (matrixDet_hasDerivAt_realCurve (fun t => h t q) r hDiff hNZ).deriv
  have hDetAt : (h r q).det = r^m * F r := congrFun hDet r
  have hJ' : deriv (fun t => t^m * F t) r = r^m * F r * τ := by simpa only [hDet, hDetAt] using hJ
  have hPow := mul_deriv_pow r m
  have hProd : deriv (fun t => t^m * F t) r =
      deriv (fun t => t^m) r * F r + r^m * deriv F r :=
    deriv_fun_mul (hasDerivAt_pow m r).differentiableAt hF
  have hEq : r^m * (F r * (r * τ)) = r^m * ((m : ℝ) * F r + r * deriv F r) := by
    calc
      _ = r * deriv (fun t => t^m * F t) r := by rw [hJ']; ring
      _ = _ := by
        rw [hProd, mul_add r, ← mul_assoc r (deriv (fun t => t^m) r), hPow]
        ring
  have hCancel := mul_left_cancel₀ (pow_ne_zero m hr) hEq
  have hTrace : r * τ = (m : ℝ) + r * (deriv F r / F r) := by
    have hFne : F r ≠ 0 := hF₀
    field_simp [hFne]
    linear_combination hCancel
  change r * ((1 / 2 : ℝ) • ((h r q)⁻¹ * collarSliceMetricDerivative h r q)).trace = _
  rw [Matrix.trace_smul, smul_eq_mul]
  change r * ((1 / 2 : ℝ) * τ) = (Fintype.card I : ℝ) + r / 2 * (deriv F r / F r)
  have hm : (m : ℝ) = 2 * (Fintype.card I : ℝ) := by simp [m, Nat.cast_mul]
  calc
    _ = (r * τ) / 2 := by ring
    _ = _ := by rw [hTrace, hm]; ring

theorem thinTubeSliceRegularDeterminant_contDiffAt
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (n : ℕ∞ω) (p : ℝ × V (I := I) (J := J))
    (ha : ∀ i j, ContDiffAt ℝ n (fun z => A z.1 z.2 i j) p)
    (hc : ∀ i j, ContDiffAt ℝ n (fun z => C z.1 z.2 i j) p)
    (hb : ∀ i j, ContDiffAt ℝ n (fun z => B z.1 z.2 i j) p) :
    ContDiffAt ℝ n (fun z => thinTubeSliceRegularDeterminant A C B z.1 z.2) p := by
  unfold thinTubeSliceRegularDeterminant
  apply coordinateMatrixDet_contDiffAt
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact ha i j
  · exact contDiffAt_fst.mul (hc i j)
  · exact contDiffAt_fst.mul (hc j i)
  · exact hb i j

/-- The scaled mean curvature approaches the angular dimension uniformly
on compact slice-coordinate sets. -/
theorem thinTubeShapeTrace_scaled_eventually_near_dimension
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (hA₀ : ∀ q ∈ K, IsUnit (A 0 q).det) (hB₀ : ∀ q ∈ K, IsUnit (B 0 q).det) :
    ∀ᶠ r in 𝓝 0, ∀ q ∈ K, r ≠ 0 →
      |r * (collarShapeOperator (thinTubeSliceMetric A C B) r q).trace - (Fintype.card I : ℝ)| < ε := by
  let F := thinTubeSliceRegularDeterminant A C B
  let E (p : ℝ × V (I := I) (J := J)) := p.1 / 2 * (deriv (fun t => F t p.2) p.1 / F p.1 p.2)
  apply hK.eventually_forall_of_forall_eventually
  intro q hq
  have hFreg : ContDiffAt ℝ 2 (fun p => F p.1 p.2) (0, q) :=
    thinTubeSliceRegularDeterminant_contDiffAt A C B 2 (0, q) (hA q hq) (hC q hq) (hB q hq)
  have hF₀ : F 0 q ≠ 0 := by
    change thinTubeSliceRegularDeterminant A C B 0 q ≠ 0
    rw [thinTubeSliceRegularDeterminant_zero]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp (hA₀ q hq)) (isUnit_iff_ne_zero.mp (hB₀ q hq))
  have hDr := collarFamily_radialDerivative_contDiffAt F (0, q) hFreg
  have hCont : ContinuousAt E (0, q) :=
    (continuousAt_fst.div_const 2).mul (hDr.continuousAt.div hFreg.continuousAt hF₀)
  have hSmall : ∀ᶠ p in 𝓝 (0, q), |E p| < ε := by
    have h₀ : |E (0, q)| ∈ Iio ε := by
      show |E (0, q)| < ε
      simpa [E] using hε
    exact hCont.abs.eventually (isOpen_Iio.eventually_mem h₀)
  have hUnit : ∀ᶠ p in 𝓝 (0, q), F p.1 p.2 ≠ 0 :=
    hFreg.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hF₀)
  have hSlice (i j : I ⊕ J) : ∀ᶠ p in 𝓝 (0, q),
      ContDiffAt ℝ 2 (fun z => thinTubeSliceMetric A C B z.1 z.2 i j) p :=
    (thinTubeSliceMetric_contDiffAt A C B 2 (0, q) (hA q hq) (hC q hq) (hB q hq) i j).eventually (by norm_num)
  filter_upwards [hSmall, hUnit, hFreg.eventually (by norm_num),
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hSlice i)]
    with p hE hU hFp hMetric
  intro hr
  have hEmbed : ContDiffAt ℝ 2 (fun t : ℝ => (t, p.2)) p.1 := contDiffAt_id.prodMk contDiffAt_const
  have hDiff (i j : I ⊕ J) : DifferentiableAt ℝ (fun t => thinTubeSliceMetric A C B t p.2 i j) p.1 := by
    have h := ((hMetric i j).comp p.1 hEmbed).differentiableAt (by norm_num)
    simpa only [Function.comp_def] using h
  have hFdiff : DifferentiableAt ℝ (fun t => F t p.2) p.1 := by
    have h := (hFp.comp p.1 hEmbed).differentiableAt (by norm_num)
    simpa only [Function.comp_def] using h
  rw [thinTubeShapeTrace_mul_eq A C B p.1 p.2 hr hDiff hFdiff hU]
  change |(Fintype.card I : ℝ) + E p - (Fintype.card I : ℝ)| < ε
  rwa [add_sub_cancel_left]

/-- At small nonzero radius the absolute mean curvature is bounded by
the angular dimension plus one, divided by the absolute radius. -/
theorem thinTubeShapeTrace_eventually_abs_le_inv_radius
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K)
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (hA₀ : ∀ q ∈ K, IsUnit (A 0 q).det) (hB₀ : ∀ q ∈ K, IsUnit (B 0 q).det) :
    ∀ᶠ r in 𝓝 0, ∀ q ∈ K, r ≠ 0 →
      |(collarShapeOperator (thinTubeSliceMetric A C B) r q).trace| ≤ ((Fintype.card I : ℝ) + 1) / |r| := by
  filter_upwards [thinTubeShapeTrace_scaled_eventually_near_dimension A C B hK zero_lt_one hA hC hB hA₀ hB₀]
    with r hLimit q hq hr
  let n : ℝ := Fintype.card I
  let H := (collarShapeOperator (thinTubeSliceMetric A C B) r q).trace
  have hNear : |r * H - n| < 1 := hLimit q hq hr
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hAbs : |r * H| ≤ n + 1 := by
    calc
      _ = |(r * H - n) + n| := by rw [sub_add_cancel]
      _ ≤ |r * H - n| + |n| := abs_add_le _ _
      _ ≤ n + 1 := by rw [abs_of_nonneg hn, add_comm n]; exact add_le_add hNear.le le_rfl
  rw [abs_mul, mul_comm] at hAbs
  exact (le_div_iff₀ (abs_pos.mpr hr)).mpr hAbs

end

end Uniruledness.AbelianCover
