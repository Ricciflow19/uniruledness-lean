import Uniruledness.AbelianCover.DiffeomorphismRiemannianMetric
import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! Recover the metric in the original atlas from a real coordinate recharting. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Set
open scoped ContDiff Manifold

noncomputable section

variable {I E M : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev V (I : Type*) := I → ℝ
private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

set_option maxHeartbeats 5100000 in
/-- Recover the original native metric and its chart matrices from a
metric in the linearly recharted real coordinate model. -/
theorem exists_nativeMetric_of_linearModelMetric (B : V I ≃L[ℝ] E) :
    letI := realLinearChartedSpace (M := M) B.symm
    letI := realLinearChartedSpace_isManifold (M := M) (n := ∞) B.symm
    ∀ (G : ContMDiffRiemannianMetric (Model (V I)) ∞ (V I) (TangentSpace (M := M) (Model (V I)))),
      ∃ g : ContMDiffRiemannianMetric (Model E) ∞ E (TangentSpace (M := M) (Model E)),
        ∀ (p : M) (x : V I), B x ∈ (chartAt E p).target →
          riemannianMetricCoordinateMatrix g p B x = riemannianPreferredChartMatrix G p x := by
  let : ChartedSpace (V I) M := realLinearChartedSpace (M := M) B.symm
  let : IsManifold (Model (V I)) ∞ M := realLinearChartedSpace_isManifold (M := M) (n := ∞) B.symm
  intro G
  let D : M ≃ₘ^∞⟮Model E, Model (V I)⟯ M :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := contMDiff_id_to_realLinearChartedSpace (M := M) B.symm
      contMDiff_invFun := contMDiff_id_from_realLinearChartedSpace (M := M) B.symm }
  let g := diffeomorphPullbackNativeMetric D G
  refine ⟨g, ?_⟩
  intro p x hx
  let c := chartAt E p
  let c' := chartAt (V I) p
  let q := c.symm (B x)
  have hx' : x ∈ c'.target := by
    change x ∈ (realLinearModelChart B.symm c).target
    rw [realLinearModelChart_target]
    exact hx
  have hInv (y : V I) : c'.symm y = D (c.symm (B y)) := rfl
  have hB : HasMFDerivAt (Model (V I)) (Model E) B x (B : V I →L[ℝ] E) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr B.hasFDerivAt
  have hc : HasMFDerivAt (Model E) (Model E) c.symm (B x) (mfderiv (Model E) (Model E) c.symm (B x)) :=
    (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx).hasMFDerivAt
  have hD : HasMFDerivAt (Model E) (Model (V I)) D q (mfderiv (Model E) (Model (V I)) D q) :=
    ((D.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt
  have hDC := HasMFDerivAt.comp x hD (HasMFDerivAt.comp x hc hB)
  have hDeriv (v : V I) : mfderiv (Model (V I)) (Model (V I)) c'.symm x v =
      mfderiv (Model E) (Model (V I)) D q (mfderiv (Model E) (Model E) c.symm (B x) (B v)) := by
    have hEq : (c'.symm : V I → M) = D ∘ c.symm ∘ B := funext hInv
    rw [hEq]
    exact congrArg (fun L : V I →L[ℝ] V I => L v) hDC.mfderiv
  have hPair (v w : V I) :
      v ⬝ᵥ (riemannianMetricCoordinateMatrix g p B x *ᵥ w) =
        v ⬝ᵥ (riemannianPreferredChartMatrix G p x *ᵥ w) := by
    rw [riemannianMetricCoordinateMatrix_pair_of_chartInverse g p B x v w hx,
      realMetricCoordinateMatrix_pair_chartInverse G p x v w hx']
    let A : E →L[ℝ] E := mfderiv (Model E) (Model E) c.symm (B x)
    let C : V I →L[ℝ] V I := mfderiv (Model (V I)) (Model (V I)) c'.symm x
    let L : E →L[ℝ] V I := mfderiv (Model E) (Model (V I)) D q
    change g.inner q (A (B v)) (A (B w)) = G.inner (D q) (C v) (C w)
    rw [show C v = L (A (B v)) from hDeriv v, show C w = L (A (B w)) from hDeriv w]
    exact diffeomorphPullbackNativeMetric_inner D G q _ _
  ext i j
  have h := hPair (Pi.single i 1) (Pi.single j 1)
  simpa only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] using h

end

end Uniruledness.AbelianCover
