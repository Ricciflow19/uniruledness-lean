import Uniruledness.AbelianCover.CoordinatePullbackConnection

/-! Composition and reindexing of coordinate metric pullbacks. -/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

private abbrev V (I : Type*) := I → ℝ

omit [DecidableEq K] in
theorem coordinateMetricPullback_comp (g : V K → Matrix K K ℝ) (f : V J → V K) (h : V I → V J)
    (x : V I) (hf : DifferentiableAt ℝ f (h x)) (hh : DifferentiableAt ℝ h x) :
    coordinateMetricPullback g (f ∘ h) x = coordinateMetricPullback (coordinateMetricPullback g f) h x := by
  ext i j
  rw [coordinateMetricPullback_apply, coordinateMetricPullback_apply,
    coordinateMetricPullback_pair, fderiv_comp x hf hh]
  rfl

theorem coordinateMetricPullback_id (g : V I → Matrix I I ℝ) :
    coordinateMetricPullback g id = g := by
  funext x
  ext i j
  rw [coordinateMetricPullback_apply, fderiv_id]
  simp only [ContinuousLinearMap.id_apply, id_eq, single_one_dotProduct, Matrix.mulVec, dotProduct_single_one]

/-- Reindex a coordinate vector along an index equivalence. -/
def coordinateReindex (e : I ≃ J) : V I →L[ℝ] V J :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)

/-- Reindexing coordinates and reindexing back are continuous linear inverses. -/
def coordinateReindexEquiv (e : I ≃ J) : V I ≃L[ℝ] V J where
  toFun := coordinateReindex e
  invFun := coordinateReindex e.symm
  left_inv x := by
    funext i
    simp [coordinateReindex]
  right_inv x := by
    funext j
    simp [coordinateReindex]
  map_add' := (coordinateReindex e).map_add
  map_smul' := (coordinateReindex e).map_smul
  continuous_toFun := (coordinateReindex e).continuous
  continuous_invFun := (coordinateReindex e.symm).continuous

omit [Fintype I] [Fintype J] in
theorem coordinateReindex_single (e : I ≃ J) (i : I) :
    coordinateReindex e (Pi.single i 1) = Pi.single (e i) 1 := by
  funext j
  simp [coordinateReindex, Pi.single_apply, Equiv.symm_apply_eq]

theorem coordinateMetricPullback_reindex (g : V J → Matrix J J ℝ) (e : I ≃ J) (x : V I) (i j : I) :
    coordinateMetricPullback g (coordinateReindex e) x i j = g (coordinateReindex e x) (e i) (e j) := by
  rw [coordinateMetricPullback_apply, (coordinateReindex e).hasFDerivAt.fderiv,
    coordinateReindex_single, coordinateReindex_single, single_one_dotProduct, Matrix.mulVec, dotProduct_single_one]

end

end Uniruledness.AbelianCover
