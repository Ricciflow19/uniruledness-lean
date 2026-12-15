import Uniruledness.AbelianCover.InducedRiemannianMetric
import Uniruledness.AbelianCover.ScaledStereographicEmbedding
import Uniruledness.AbelianCover.RoundStereographicScalarCurvature

/-! The round PSC metric on the native sphere manifold. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)]

private abbrev Sphere := sphere (0 : F) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The round metric is the one induced by the actual inclusion of
the sphere into its ambient real inner product space. -/
def unitSphereRoundRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (Euc n) (TangentSpace (M := Sphere (F := F)) (𝓡 n)) :=
  inducedInnerProductRiemannianMetric (Subtype.val : Sphere (F := F) → F)
    contMDiff_coe_sphere injective_mvfderiv_subtypeVal_sphere

private def euclideanCoordinateBasis (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] Euc n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private def doubleEuclideanCoordinates (n : ℕ) : Euc n ≃L[ℝ] Euc n where
  toFun x := (2 : ℝ) • x
  invFun x := (2 : ℝ)⁻¹ • x
  left_inv x := by change (2 : ℝ)⁻¹ • ((2 : ℝ) • x) = x; rw [smul_smul]; norm_num
  right_inv x := by change (2 : ℝ) • ((2 : ℝ)⁻¹ • x) = x; rw [smul_smul]; norm_num
  map_add' x y := smul_add _ _ _
  map_smul' c x := by change (2 : ℝ) • (c • x) = c • ((2 : ℝ) • x); rw [smul_smul, smul_smul, mul_comm]
  continuous_toFun := continuous_id.const_smul (2 : ℝ)
  continuous_invFun := continuous_id.const_smul (2 : ℝ)⁻¹

/-- The factor of two converts mathlib's sphere chart to round
stereographic coordinates with denominator 1 + |x|². -/
def unitSphereRoundCoordinateBasis (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] Euc n :=
  (euclideanCoordinateBasis n).trans (doubleEuclideanCoordinates n)

/-- The angular orthonormal frame associated with the rescaled
stereographic chart at a point of the unit sphere. -/
def unitSphereStereographicOrthogonalBasis (p : Sphere (F := F)) :
    (Fin n → ℝ) ≃L[ℝ] (ℝ ∙ ((-p : Sphere (F := F)) : F))ᗮ :=
  (euclideanCoordinateBasis n).trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere (-p))).repr.symm.toContinuousLinearEquiv

/-- In the orthogonal frame, the coordinate pairing is the usual real dot product. -/
theorem unitSphereStereographicOrthogonalBasis_inner (p : Sphere (F := F)) (u w : Fin n → ℝ) :
    ⟪unitSphereStereographicOrthogonalBasis p u, unitSphereStereographicOrthogonalBasis p w⟫_ℝ = u ⬝ᵥ w := by
  let B := euclideanCoordinateBasis n
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere (-p))).repr
  change ⟪U.symm (B u), U.symm (B w)⟫_ℝ = _
  rw [U.symm.inner_map_map]
  change ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℝ = _
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- The normalized sphere chart used by the native cylinder is the
same stereographic map used in the geodesic initial velocities. -/
theorem unitSphereRoundChartInverse_eq_scaledStereographicEmbedding
    (p : Sphere (F := F)) (x : Fin n → ℝ) :
    ((chartAt (Euc n) p).symm (unitSphereRoundCoordinateBasis n x) : F) =
      scaledStereographicEmbedding ((-p : Sphere (F := F)) : F) (unitSphereStereographicOrthogonalBasis p x) := by
  let v := -p
  have hv : ‖(v : F)‖ = 1 := norm_eq_of_mem_sphere v
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere v)).repr
  let B := euclideanCoordinateBasis n
  change ((stereographic' n v).symm ((2 : ℝ) • B x) : F) = scaledStereographicEmbedding (v : F) (U.symm (B x))
  rw [scaledStereographicEmbedding_eq_stereoInvFun hv]
  change (stereoInvFun hv (U.symm ((2 : ℝ) • B x)) : F) = (stereoInvFun hv ((2 : ℝ) • U.symm (B x)) : F)
  rw [map_smul]

set_option maxHeartbeats 3300000 in
/-- In the rescaled native sphere chart, the induced metric has exactly
the standard round stereographic coefficient matrix. -/
theorem unitSphereRoundRiemannianMetric_coordinateMatrix
    (p : Sphere (F := F)) (x : Fin n → ℝ) :
    riemannianMetricCoordinateMatrix (unitSphereRoundRiemannianMetric (n := n) (F := F)) p
      (unitSphereRoundCoordinateBasis n) x =
    conformalCoordinateMetric roundStereographicScale x := by
  let v := -(p : Sphere (F := F))
  have hv : ‖(v : F)‖ = 1 := norm_eq_of_mem_sphere v
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere v)).repr
  let B := euclideanCoordinateBasis n
  let e := unitSphereRoundCoordinateBasis n
  let A := (U.symm.toContinuousLinearEquiv : Euc n →L[ℝ] (ℝ ∙ (v : F))ᗮ).comp (B : (Fin n → ℝ) →L[ℝ] Euc n)
  let c := chartAt (Euc n) p
  let G : Euc n → F := Subtype.val ∘ c.symm
  have hx : e x ∈ c.target := by change e x ∈ (stereographic' n v).target; simp
  have hChart : G ∘ e = scaledStereographicEmbedding (v : F) ∘ A := by
    funext y
    change ((stereographic' n v).symm ((2 : ℝ) • B y) : F) = scaledStereographicEmbedding (v : F) (A y)
    rw [scaledStereographicEmbedding_eq_stereoInvFun hv]
    change (stereoInvFun hv (U.symm ((2 : ℝ) • B y)) : F) = (stereoInvFun hv ((2 : ℝ) • U.symm (B y)) : F)
    rw [map_smul]
  have hInv := ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := p) _ hx).contMDiffAt
    (c.open_target.mem_nhds hx))
  have hG : DifferentiableAt ℝ G (e x) := by
    have h := contMDiffAt_iff_contDiffAt.mp ((contMDiff_coe_sphere (m := ∞) (n := n) (c.symm (e x))).comp (e x) hInv)
    exact h.differentiableAt (by simp)
  have hComp := (hG.hasFDerivAt.comp x e.hasFDerivAt).fderiv
  rw [hChart, fderiv_comp x ((scaledStereographicEmbedding_contDiff hv).differentiable (by simp) (A x))
    A.differentiableAt, A.hasFDerivAt.fderiv] at hComp
  have hDiff (u : Fin n → ℝ) :
      fderiv ℝ G (e x) (e u) = fderiv ℝ (scaledStereographicEmbedding (v : F)) (A x) (A u) :=
    (congrArg (fun L : (Fin n → ℝ) →L[ℝ] F => L u) hComp).symm
  have hInner (u w : Fin n → ℝ) : ⟪A u, A w⟫_ℝ = u ⬝ᵥ w := by
    change ⟪U.symm (B u), U.symm (B w)⟫_ℝ = u ⬝ᵥ w
    rw [U.symm.inner_map_map]
    change ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℝ = _
    simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hNorm : ‖A x‖ ^ 2 = ∑ k, (x k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hInner]
    simp only [dotProduct, pow_two]
  ext i j
  have hCoord := inducedInnerProductRiemannianMetric_coordinateMatrix (Subtype.val : Sphere (F := F) → F)
    (contMDiff_coe_sphere (m := ∞) (n := n)) injective_mvfderiv_subtypeVal_sphere p e x hx i j
  change riemannianMetricCoordinateMatrix (unitSphereRoundRiemannianMetric (n := n) (F := F)) p e x i j =
    ⟪fderiv ℝ G (e x) (e (Pi.single i 1)), fderiv ℝ G (e x) (e (Pi.single j 1))⟫_ℝ at hCoord
  change riemannianMetricCoordinateMatrix (unitSphereRoundRiemannianMetric (n := n) (F := F)) p e x i j =
    conformalCoordinateMetric roundStereographicScale x i j
  rw [hCoord, hDiff, hDiff, scaledStereographicEmbedding_fderiv_inner hv, hInner]
  change (4 / (‖A x‖ ^ 2 + 1) ^ 2) * ((Pi.single i 1 : Fin n → ℝ) ⬝ᵥ Pi.single j 1) =
    (4 / (1 + ∑ k, (x k) ^ 2) ^ 2) * (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [hNorm, dotProduct_single_one, Matrix.one_apply, add_comm (∑ k, (x k) ^ 2)]
  simp [Pi.single_apply, eq_comm]

/-- The genuine round metric on the native unit sphere has positive
scalar curvature in dimension at least two. -/
theorem unitSphereRoundRiemannianMetric_scalarCurvature_pos (hn : 1 < n)
    (p : Sphere (F := F)) (x : Fin n → ℝ) :
    let g := riemannianMetricCoordinateMatrix (unitSphereRoundRiemannianMetric (n := n) (F := F)) p
      (unitSphereRoundCoordinateBasis n)
    0 < coordinateScalarCurvature g (coordinateChristoffel g) x := by
  have h := funext (unitSphereRoundRiemannianMetric_coordinateMatrix (n := n) p)
  dsimp only
  rw [h]
  exact roundStereographicScalarCurvature_pos x (by simpa only [Fintype.card_fin] using hn)

end

end Uniruledness.AbelianCover
