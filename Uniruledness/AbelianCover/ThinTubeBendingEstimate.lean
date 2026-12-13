import Uniruledness.AbelianCover.CollarBending
import Uniruledness.AbelianCover.ThinTubeMeanCurvature
import Uniruledness.AbelianCover.ThinTubeSliceCurvature

/-!
# Scalar curvature of a bend in a thin coordinate tube
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V := I ⊕ J → ℝ

/-- At a small positive tube radius `ρ`, bending with speed `v` and
acceleration `a` gives a scalar-curvature lower bound
`v² δ + (1-v²) β/ρ² - 2 |a| (k+1)/ρ`. Here `δ` bounds the original
scalar curvature and `k` is the angular dimension. -/
theorem thinTubeBending_eventually_scalarCurvature_lower_bound
    (A : ℝ → V (I := I) (J := J) → Matrix I I ℝ) (C : ℝ → V (I := I) (J := J) → Matrix I J ℝ)
    (B : ℝ → V (I := I) (J := J) → Matrix J J ℝ)
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) (β : ℝ)
    (hA₀ : ∀ z, A 0 z = a (firstCoordinateProjection z))
    (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hASymm : ∀ t z i j, A t z i j = A t z j i) (hBSymm : ∀ t z i j, B t z i j = B t z j i)
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (ha : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (haDet : ∀ q ∈ K, IsUnit (a (firstCoordinateProjection q)).det)
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det)
    (hPos : ∀ q ∈ K, β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection q)) :
    ∀ᶠ ρ in 𝓝 0, ∀ q ∈ K, 0 < ρ → ∀ (r : ℝ → ℝ) (t : ℝ),
      r t = ρ → ContDiffAt ℝ 2 r t → |deriv r t| ≤ 1 →
      let g := collarCoordinateMetric (thinTubeSliceMetric A C B)
      let g' := collarCoordinateMetric (fun s => thinTubeSliceMetric A C B (r s))
      ∀ δ, δ ≤ coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint ρ q) →
        (deriv r t)^2 * δ + (1 - (deriv r t)^2) * (β / ρ^2) -
          2 * |deriv (deriv r) t| * (((Fintype.card I : ℝ) + 1) / ρ) ≤
          coordinateScalarCurvature g' (coordinateChristoffel g') (collarCoordinatePoint t q) := by
  let h := thinTubeSliceMetric A C B
  have hAS (q : V (I := I) (J := J)) (hq : q ∈ K) : IsUnit (A 0 q).det := (hA₀ q).symm ▸ haDet q hq
  have hBS (q : V (I := I) (J := J)) (hq : q ∈ K) : IsUnit (B 0 q).det := (hB₀ q).symm ▸ hbDet q hq
  have hSymm (s : ℝ) (z : V (I := I) (J := J)) (i j : I ⊕ J) : h s z i j = h s z j i := by
    rcases i with i | i <;> rcases j with j | j <;> simp [h, thinTubeSliceMetric, hASymm, hBSymm]
  have hGerm : ∀ᶠ ρ in 𝓝 0, ∀ q ∈ K,
      (∀ i j, ContDiffAt ℝ 2 (fun p => h p.1 p.2 i j) (ρ, q)) ∧
        thinTubeSliceRegularDeterminant A C B ρ q ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have hReg := thinTubeSliceRegularDeterminant_contDiffAt A C B 2 (0, q) (hA q hq) (hC q hq) (hB q hq)
    have hNZ : thinTubeSliceRegularDeterminant A C B 0 q ≠ 0 := by
      rw [thinTubeSliceRegularDeterminant_zero]
      exact mul_ne_zero (isUnit_iff_ne_zero.mp (hAS q hq)) (isUnit_iff_ne_zero.mp (hBS q hq))
    have hNear := hReg.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hNZ)
    have hR (i j : I ⊕ J) : ∀ᶠ p in 𝓝 (0, q), ContDiffAt ℝ 2 (fun z => h z.1 z.2 i j) p :=
      (thinTubeSliceMetric_contDiffAt A C B 2 (0, q) (hA q hq) (hC q hq) (hB q hq) i j).eventually (by norm_num)
    exact (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hR i)).and hNear
  have hSlice := thinTubeSliceScalarCurvature_eventually_gt_inv_sq A C B a b hK β
    hA₀ hB₀ hA hC hB ha haDet hbDet hPos
  have hShape := thinTubeShapeTrace_eventually_abs_le_inv_radius A C B hK hA hC hB hAS hBS
  filter_upwards [hGerm, hSlice, hShape] with ρ hR hL hS
  intro q hq hρ r t hrt hr hv
  dsimp only
  intro δ hδ
  have hDet : IsUnit (h ρ q).det := by
    change IsUnit (thinTubeSliceMetric A C B ρ q).det
    rw [thinTubeSliceMetric_det]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hρ.ne') (hR q hq).2)
  exact coordinateScalarCurvature_collar_bending_lower_bound h r t q hSymm
    (by rw [hrt]; exact (hR q hq).1) (by rw [hrt]; exact hDet) hr hv
    (A := δ) (B := β / ρ^2) (H := ((Fintype.card I : ℝ) + 1) / ρ)
    (by rw [hrt]; exact hδ)
    (by rw [hrt]; exact (hL q hq hρ.ne').le)
    (by rw [hrt]; simpa only [abs_of_pos hρ] using hS q hq hρ.ne')

end

end Uniruledness.AbelianCover
