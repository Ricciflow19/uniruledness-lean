import Uniruledness.AbelianCover.CoordinatePullbackConnection

/-! Pullback by a product of coordinate maps. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff

noncomputable section

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

private abbrev V (I : Type*) := I → ℝ

/-- The coordinate map which acts independently on the two factors. -/
def coordinateProductMap (f : V I → V K) (h : V J → V L) (x : V (I ⊕ J)) : V (K ⊕ L) :=
  Sum.elim (f (firstCoordinateProjection x)) (h (secondCoordinateProjection x))

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] in
theorem coordinateProductMap_contDiffAt (f : V I → V K) (h : V J → V L) (x : V (I ⊕ J)) {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f (firstCoordinateProjection x))
    (hh : ContDiffAt ℝ n h (secondCoordinateProjection x)) :
    ContDiffAt ℝ n (coordinateProductMap f h) x := by
  rw [contDiffAt_pi]
  intro i
  cases i with
  | inl i =>
    exact (contDiff_apply ℝ (fun _ : K => ℝ) i).contDiffAt.comp x
      (hf.comp x (firstCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt)
  | inr i =>
    exact (contDiff_apply ℝ (fun _ : L => ℝ) i).contDiffAt.comp x
      (hh.comp x (secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] in
theorem coordinateProductMap_fderiv (f : V I → V K) (h : V J → V L) (x w : V (I ⊕ J))
    (hf : DifferentiableAt ℝ f (firstCoordinateProjection x))
    (hh : DifferentiableAt ℝ h (secondCoordinateProjection x)) :
    fderiv ℝ (coordinateProductMap f h) x w =
      Sum.elim (fderiv ℝ f (firstCoordinateProjection x) (firstCoordinateProjection w))
        (fderiv ℝ h (secondCoordinateProjection x) (secondCoordinateProjection w)) := by
  let A := (fderiv ℝ f (firstCoordinateProjection x)).comp (firstCoordinateProjection (I := I) (J := J))
  let B := (fderiv ℝ h (secondCoordinateProjection x)).comp (secondCoordinateProjection (I := I) (J := J))
  let D : V (I ⊕ J) →L[ℝ] V (K ⊕ L) := ContinuousLinearMap.pi
    (Sum.elim (fun k => (ContinuousLinearMap.proj k).comp A) (fun l => (ContinuousLinearMap.proj l).comp B))
  have hD : HasFDerivAt (coordinateProductMap f h) D x := by
    rw [hasFDerivAt_pi]
    intro i
    cases i with
    | inl i =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) i).hasFDerivAt.comp x
        (hf.hasFDerivAt.comp x (firstCoordinateProjection (I := I) (J := J)).hasFDerivAt)
    | inr i =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) i).hasFDerivAt.comp x
        (hh.hasFDerivAt.comp x (secondCoordinateProjection (I := I) (J := J)).hasFDerivAt)
  rw [hD.fderiv]
  funext i
  cases i <;> rfl

omit [DecidableEq I] [DecidableEq J] in
theorem productCoordinateMetric_pair (g : V I → Matrix I I ℝ) (b : V J → Matrix J J ℝ)
    (x u w : V (I ⊕ J)) :
    u ⬝ᵥ (productCoordinateMetric g b x *ᵥ w) =
      firstCoordinateProjection u ⬝ᵥ (g (firstCoordinateProjection x) *ᵥ firstCoordinateProjection w) +
      secondCoordinateProjection u ⬝ᵥ (b (secondCoordinateProjection x) *ᵥ secondCoordinateProjection w) := by
  have hU : Sum.elim (firstCoordinateProjection u) (secondCoordinateProjection u) = u :=
    Sum.elim_comp_inl_inr u
  have hW : Sum.elim (firstCoordinateProjection w) (secondCoordinateProjection w) = w :=
    Sum.elim_comp_inl_inr w
  conv_lhs => rw [← hU, ← hW]
  rw [productCoordinateMetric, Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  rfl

omit [DecidableEq K] [DecidableEq L] in
/-- Pulling back a block product metric by a product map pulls back each
factor's metric independently. -/
theorem coordinateMetricPullback_product (g : V K → Matrix K K ℝ) (b : V L → Matrix L L ℝ)
    (f : V I → V K) (h : V J → V L) (x : V (I ⊕ J))
    (hf : DifferentiableAt ℝ f (firstCoordinateProjection x))
    (hh : DifferentiableAt ℝ h (secondCoordinateProjection x)) :
    coordinateMetricPullback (productCoordinateMetric g b) (coordinateProductMap f h) x =
      productCoordinateMetric (coordinateMetricPullback g f) (coordinateMetricPullback b h) x := by
  have hPair (u w : V (I ⊕ J)) :
      u ⬝ᵥ (coordinateMetricPullback (productCoordinateMetric g b) (coordinateProductMap f h) x *ᵥ w) =
        u ⬝ᵥ (productCoordinateMetric (coordinateMetricPullback g f) (coordinateMetricPullback b h) x *ᵥ w) := by
    rw [coordinateMetricPullback_pair, productCoordinateMetric_pair, productCoordinateMetric_pair,
      coordinateProductMap_fderiv f h x u hf hh, coordinateProductMap_fderiv f h x w hf hh,
      coordinateMetricPullback_pair, coordinateMetricPullback_pair]
    rfl
  ext i j
  have hEntry := hPair (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, Matrix.mulVec, dotProduct_single_one,
    single_one_dotProduct, Matrix.mulVec, dotProduct_single_one] at hEntry
  exact hEntry

end

end Uniruledness.AbelianCover
