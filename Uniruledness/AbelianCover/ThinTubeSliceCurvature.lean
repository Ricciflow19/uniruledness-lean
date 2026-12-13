import Uniruledness.AbelianCover.ParametricCoordinateScalarCurvature
import Uniruledness.AbelianCover.RoundStereographicScalarCurvature
import Uniruledness.AbelianCover.ThinTubeSliceCoordinates

/-!
# A uniform scalar-curvature lower bound for thin tube slices
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V := I ⊕ J → ℝ

/-- On compact sets of slice coordinates, scalar curvature is bounded below
by `β/r²` at small nonzero radius if the angular limiting scalar curvature
is strictly larger than `β`. The tangent block of the limit is flat after
rescaling. -/
theorem thinTubeSliceScalarCurvature_eventually_gt_inv_sq
    (A : ℝ → V (I := I) (J := J) → Matrix I I ℝ)
    (C : ℝ → V (I := I) (J := J) → Matrix I J ℝ)
    (B : ℝ → V (I := I) (J := J) → Matrix J J ℝ)
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) (β : ℝ)
    (hA₀ : ∀ z, A 0 z = a (firstCoordinateProjection z))
    (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (ha : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (haDet : ∀ q ∈ K, IsUnit (a (firstCoordinateProjection q)).det)
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det)
    (hPos : ∀ q ∈ K, β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection q)) :
    ∀ᶠ r in 𝓝 0, ∀ q ∈ K, r ≠ 0 →
      β / r^2 < coordinateScalarCurvature (thinTubeSliceMetric A C B r)
        (coordinateChristoffel (thinTubeSliceMetric A C B r)) q := by
  let G := thinTubeNormalizedSliceMetric A C B
  let Q := thinTubeNormalizedSlicePoint (I := I) (J := J)
  let R (p : ℝ × V (I := I) (J := J)) := coordinateScalarCurvature (G p) (coordinateChristoffel (G p)) (Q p.2)
  let P (p : ℝ × V (I := I) (J := J)) := (p, Q p.2)
  apply hK.eventually_forall_of_forall_eventually
  intro q hq
  have hQ : firstCoordinateProjection (Q q) = firstCoordinateProjection q := rfl
  have hG : G (0, q) = productCoordinateMetric a (fun _ => b (secondCoordinateProjection q)) :=
    thinTubeNormalizedSliceMetric_zero A C B a b hA₀ hB₀ q
  have hDet₀ : IsUnit (G (0, q) (Q q)).det := by
    rw [hG, productCoordinateMetric, Matrix.det_fromBlocks_zero₂₁, hQ]
    exact (haDet q hq).mul (hbDet q hq)
  have hReg₀ (i j : I ⊕ J) : ContDiffAt ℝ 2 (fun z => G z.1 z.2 i j) ((0, q), Q q) :=
    thinTubeNormalizedSliceMetric_contDiffAt_anchor A C B 2 (0, q) (hA q hq) (hC q hq) (hB q hq) i j
  have hR₀ : β < R (0, q) := by
    have hLimit := coordinateScalarCurvature_product_const_of_contDiffAt a (b (secondCoordinateProjection q)) (Q q)
      (by simpa only [hQ] using ha q hq) (by simpa only [hQ] using haDet q hq) (hbDet q hq)
    change β < coordinateScalarCurvature (G (0, q)) (coordinateChristoffel (G (0, q))) (Q q)
    rw [hG, hLimit, hQ]
    exact hPos q hq
  have hP : ContinuousAt P (0, q) := continuousAt_id.prodMk (Q.continuous.continuousAt.comp continuousAt_snd)
  have hR : ContinuousAt R (0, q) := by
    let Rjoint (z : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J)) :=
      coordinateScalarCurvature (G z.1) (coordinateChristoffel (G z.1)) z.2
    have hJoint : ContinuousAt Rjoint (P (0, q)) :=
      coordinateScalarCurvature_family_continuousAt G ((0, q), Q q) hReg₀ hDet₀
    exact hJoint.comp hP
  have hBound : ∀ᶠ p in 𝓝 (0, q), β < R p := hR.eventually (isOpen_Ioi.eventually_mem hR₀)
  have hDet : ∀ᶠ p in 𝓝 (0, q), IsUnit (G p (Q p.2)).det :=
    (hP.eventually (coordinateMatrix_eventually_nonsingular_differentiable hReg₀ hDet₀)).mono fun _ h => h.1
  have hSlice (i j : I ⊕ J) : ∀ᶠ p in 𝓝 (0, q),
      ContDiffAt ℝ 2 (fun z => thinTubeSliceMetric A C B z.1 z.2 i j) p :=
    (thinTubeSliceMetric_contDiffAt A C B 2 (0, q) (hA q hq) (hC q hq) (hB q hq) i j).eventually (by norm_num)
  filter_upwards [hBound, hDet, Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hSlice i)]
      with p hLb hU hDiff
  intro hr
  have hN := thinTubeSliceMetric_isUnit_det_of_normalized A C B p.1 p.2 hr hU
  have hReg (i j : I ⊕ J) : ContDiffAt ℝ 2 (fun z => thinTubeSliceMetric A C B p.1 z i j) p.2 := by
    have hEmbed : ContDiffAt ℝ 2 (fun z : V (I := I) (J := J) => (p.1, z)) p.2 :=
      contDiffAt_const.prodMk contDiffAt_id
    have h := (hDiff i j).comp p.2 hEmbed
    simpa only [Function.comp_def] using h
  have hEq : R p = p.1^2 * coordinateScalarCurvature (thinTubeSliceMetric A C B p.1)
      (coordinateChristoffel (thinTubeSliceMetric A C B p.1)) p.2 :=
    thinTubeNormalizedSliceMetric_scalarCurvature A C B p.1 p.2 hr hN hReg
  rw [hEq] at hLb
  exact (div_lt_iff₀ (sq_pos_of_ne_zero hr)).mpr (by simpa only [mul_comm] using hLb)

omit [DecidableEq I] in
private theorem roundStereographicScale_pos' (x : I → ℝ) : 0 < roundStereographicScale x := by
  have hDen : 0 < quadraticRadialDenominator 1 x :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  exact div_pos (by norm_num) (pow_pos hDen 2)

private theorem roundStereographicMetric_contDiffAt (i j : I) (x : I → ℝ) :
    ContDiffAt ℝ 2 (fun z => conformalCoordinateMetric roundStereographicScale z i j) x := by
  have hDen : ContDiff ℝ 2 (quadraticRadialDenominator (I := I) 1) := by
    unfold quadraticRadialDenominator
    exact contDiff_const.add (ContDiff.sum fun k _ => (contDiff_apply ℝ _ k).pow 2)
  have hPos : 0 < quadraticRadialDenominator 1 x :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => sq_nonneg (x k))
  have hS : ContDiffAt ℝ 2 roundStereographicScale x :=
    contDiffAt_const.div (hDen.contDiffAt.pow 2) (pow_ne_zero 2 hPos.ne')
  exact hS.mul contDiffAt_const

/-- A round angular limit of dimension at least two gives uniform strict
positive scalar curvature of order `r⁻²` on compact thin slices. -/
theorem thinTubeRoundSliceScalarCurvature_exists_positive_lower_bound
    (A : ℝ → V (I := I) (J := J) → Matrix I I ℝ)
    (C : ℝ → V (I := I) (J := J) → Matrix I J ℝ)
    (B : ℝ → V (I := I) (J := J) → Matrix J J ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) (hDim : 1 < Fintype.card I)
    (hA₀ : ∀ z, A 0 z = conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z))
    (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in 𝓝 0, ∀ q ∈ K, r ≠ 0 →
      β / r^2 < coordinateScalarCurvature (thinTubeSliceMetric A C B r)
        (coordinateChristoffel (thinTubeSliceMetric A C B r)) q := by
  let n : ℝ := Fintype.card I
  have hn : 1 < n := by
    change (1 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast hDim
  have hRound : 0 < n * (n - 1) := mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hn)
  refine ⟨n * (n - 1) / 2, div_pos hRound (by norm_num), ?_⟩
  refine thinTubeSliceScalarCurvature_eventually_gt_inv_sq A C B
    (conformalCoordinateMetric roundStereographicScale) b hK _ hA₀ hB₀ hA hC hB
    (fun q _ i j => roundStereographicMetric_contDiffAt i j (firstCoordinateProjection q))
    (fun q _ => conformalCoordinateMetric_isUnit_det _ _ (roundStereographicScale_pos' (firstCoordinateProjection q)).ne')
    hbDet ?_
  intro q _
  rw [roundStereographicScalarCurvature]
  exact half_lt_self hRound

end

end Uniruledness.AbelianCover
