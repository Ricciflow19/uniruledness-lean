import Uniruledness.AbelianCover.CoordinatePullbackScalarCurvature
import Uniruledness.AbelianCover.ParametricCoordinateScalarCurvature
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Local scalar curvature of a pullback near a possibly singular parametrization. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ

/-- A nonsingular pullback by a map between equal-dimensional coordinate
domains forces the differential of the map to be invertible. -/
theorem exists_hasFDerivAt_equiv_of_coordinateMetricPullback_isUnit_det (g : V J → Matrix J J ℝ)
    (f : V I → V J) (x : V I) (hDim : Fintype.card I = Fintype.card J)
    (hf : DifferentiableAt ℝ f x) (hG : IsUnit (coordinateMetricPullback g f x).det) :
    ∃ L : V I ≃L[ℝ] V J, HasFDerivAt f (L : V I →L[ℝ] V J) x := by
  let D := fderiv ℝ f x
  have hInjH : Function.Injective (fun u => coordinateMetricPullback g f x *ᵥ u) :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hG)
  have hInj : Function.Injective D := by
    intro u w huw
    apply hInjH
    funext i
    have hu := coordinateMetricPullback_pair g f x (Pi.single i 1) u
    have hw := coordinateMetricPullback_pair g f x (Pi.single i 1) w
    rw [single_one_dotProduct] at hu hw
    exact hu.trans (huw ▸ hw.symm)
  have hRank : Module.finrank ℝ (V I) = Module.finrank ℝ (V J) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hDim
  have hSurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hRank).mp hInj
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv
  exact ⟨L, hf.hasFDerivAt⟩

/-- A strict ambient scalar lower bound persists on nearby nonsingular
pullbacks, including when the pullback degenerates at the reference point. -/
theorem coordinateScalarCurvature_pullback_eventually_gt (g : V J → Matrix J J ℝ)
    (f : V I → V J) (x : V I) (hDim : Fintype.card I = Fintype.card J)
    (hf : ContDiffAt ℝ 3 f x) (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (f x))
    (hG : IsUnit (g (f x)).det) (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ a b, g y a b = g y b a)
    {δ : ℝ} (hScalar : δ < coordinateScalarCurvature g (coordinateChristoffel g) (f x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (coordinateMetricPullback g f y).det →
      δ < coordinateScalarCurvature (coordinateMetricPullback g f)
        (coordinateChristoffel (coordinateMetricPullback g f)) y := by
  have hPos : ∀ᶠ y in 𝓝 (f x), δ < coordinateScalarCurvature g (coordinateChristoffel g) y :=
    (coordinateScalarCurvature_continuousAt_of_contDiffAt g (f x) hg hG).eventually
      (isOpen_Ioi.eventually_mem hScalar)
  have hReg : ∀ᶠ y in 𝓝 (f x), ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) y :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hg a b).eventually (by norm_num)
  have hDet := (coordinateMatrixDet_contDiffAt hg).continuousAt.eventually
    (isOpen_compl_singleton.eventually_mem (isUnit_iff_ne_zero.mp hG))
  have hSymm' := eventually_eventually_nhds.mpr hSymm
  let hT := hf.continuousAt.tendsto
  filter_upwards [hT.eventually hPos, hT.eventually hReg, hT.eventually hDet, hT.eventually hSymm',
    hf.eventually (by norm_num)] with y hy hg' hG' hSymm' hf' hPull
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_equiv_of_coordinateMetricPullback_isUnit_det
    g f y hDim (hf'.differentiableAt (by norm_num)) hPull
  rw [coordinateScalarCurvature_pullback g f y L hL hf' hg' (isUnit_iff_ne_zero.mpr hG') hSymm']
  exact hy

end

end Uniruledness.AbelianCover
