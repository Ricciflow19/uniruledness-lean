import Uniruledness.AbelianCover.CollarCoordinateConnection
import Uniruledness.AbelianCover.PolarTubeSliceMetric

/-! The unit radial coefficient in the pullback metric of an orthogonal polar tube. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff InnerProductSpace

noncomputable section

variable {I J E T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup T] [NormedSpace ℝ T]

private abbrev Slice := I ⊕ J → ℝ
private abbrev Radial := PUnit.{1}
private abbrev Indices := Radial ⊕ (I ⊕ J)
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ
private abbrev AmbientMetric := E × T → (E × T) →L[ℝ] (E × T) →L[ℝ] ℝ

/-- The full polar map, with the radial coordinate also allowed to vary. -/
def polarTubeMap (v : E) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (z : Indices (I := I) (J := J) → ℝ) : E × T :=
  let p := collarCoordinateComponents z
  polarTubeSliceMap v e f p.1 p.2

/-- The pullback of the ambient bilinear form by the full polar map. -/
def polarTubePullbackMetric (g : AmbientMetric (E := E) (T := T)) (v : E)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (z : Indices (I := I) (J := J) → ℝ) : Matrix (Indices (I := I) (J := J)) (Indices (I := I) (J := J)) ℝ :=
  Matrix.of fun i j => g (polarTubeMap v e f z)
    (fderiv ℝ (polarTubeMap v e f) z (Pi.single i 1)) (fderiv ℝ (polarTubeMap v e f) z (Pi.single j 1))

omit [DecidableEq I] [DecidableEq J] in
theorem polarTubeMap_fderiv {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (z u : Indices (I := I) (J := J) → ℝ) :
    let p := collarCoordinateComponents z
    let w := collarCoordinateComponents u
    fderiv ℝ (polarTubeMap v e f) z u =
      (w.1 • scaledStereographicEmbedding v (e (firstCoordinateProjection p.2)) +
        p.1 • fderiv ℝ (scaledStereographicEmbedding v) (e (firstCoordinateProjection p.2))
          (e (firstCoordinateProjection w.2)), f (secondCoordinateProjection w.2)) := by
  let C := collarCoordinateComponents (I := I ⊕ J)
  let A := (ContinuousLinearMap.fst ℝ ℝ (Slice (I := I) (J := J))).comp C
  let B := (ContinuousLinearMap.snd ℝ ℝ (Slice (I := I) (J := J))).comp C
  let P := (e.comp (firstCoordinateProjection (I := I) (J := J))).comp B
  let Q := (f.comp (secondCoordinateProjection (I := I) (J := J))).comp B
  have hΦ := ((scaledStereographicEmbedding_contDiff hv).differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt
  have h := (A.hasFDerivAt.smul hΦ).prodMk Q.hasFDerivAt
  have hF : fderiv ℝ (polarTubeMap v e f) z =
      ((A z • ((fderiv ℝ (scaledStereographicEmbedding v) (P z)).comp P)) +
        A.smulRight (scaledStereographicEmbedding v (P z))).prod Q := h.fderiv
  rw [hF]
  change (A z • fderiv ℝ (scaledStereographicEmbedding v) (P z) (P u) +
    A u • scaledStereographicEmbedding v (P z), Q u) = _
  exact congrArg (fun x : E => (x, Q u)) (add_comm _ _)

private theorem polarTubeMap_fderiv_radial {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) (z : Indices (I := I) (J := J) → ℝ) :
    fderiv ℝ (polarTubeMap v e f) z (Pi.single (.inl PUnit.unit) 1) =
      (scaledStereographicEmbedding v (e (firstCoordinateProjection (collarCoordinateComponents z).2)), 0) := by
  have hP : collarCoordinateComponents (I := I ⊕ J) (Pi.single (.inl PUnit.unit) 1) = (1, 0) := by
    ext
    · simp [collarCoordinateComponents]
    · simp [collarCoordinateComponents, secondCoordinateProjection]
  rw [polarTubeMap_fderiv hv]
  simp [hP]

private theorem polarTubeMap_fderiv_slice {v : E} (hv : ‖v‖ = 1)
    (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T) (z : Indices (I := I) (J := J) → ℝ)
    (i : I ⊕ J) :
    let p := collarCoordinateComponents z
    fderiv ℝ (polarTubeMap v e f) z (Pi.single (.inr i) 1) =
      fderiv ℝ (polarTubeSliceMap v e f p.1) p.2 (Pi.single i 1) := by
  have hP : collarCoordinateComponents (Pi.single (.inr i) 1) = (0, Pi.single i 1) := by
    ext
    · simp [collarCoordinateComponents]
    · simp [collarCoordinateComponents, secondCoordinateProjection, Pi.single_apply]
  dsimp only
  rw [polarTubeMap_fderiv hv, polarTubeSliceMap_fderiv hv]
  simp [hP]

/-- Radial metric orthogonality turns the full polar pullback into a
unit-speed collar with the actual slice pullback as its tangent block. -/
theorem polarTubePullbackMetric_eq_collarCoordinateMetric
    (g : AmbientMetric (E := E) (T := T)) (hSymm : ∀ p u w, g p u w = g p w u)
    {v : E} (hv : ‖v‖ = 1) (e : (I → ℝ) →L[ℝ] PoleOrthogonal v) (f : (J → ℝ) →L[ℝ] T)
    (z : Indices (I := I) (J := J) → ℝ)
    (hRadial : let ξ := scaledStereographicEmbedding v (e (firstCoordinateProjection (collarCoordinateComponents z).2))
      ∀ (a : E) (b : T), g (polarTubeMap v e f z) (ξ, 0) (a, b) = ⟪ξ, a⟫_ℝ) :
    polarTubePullbackMetric g v e f z = collarCoordinateMetric (polarTubeSlicePullbackMetric g v e f) z := by
  let p := collarCoordinateComponents z
  let q := e (firstCoordinateProjection p.2)
  let ξ := scaledStereographicEmbedding v q
  have hUnit : ⟪ξ, ξ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, scaledStereographicEmbedding_norm hv q, one_pow]
  have hCross (i : I ⊕ J) : g (polarTubeMap v e f z) (ξ, 0)
      (fderiv ℝ (polarTubeSliceMap v e f p.1) p.2 (Pi.single i 1)) = 0 := by
    rw [polarTubeSliceMap_fderiv hv, hRadial, real_inner_smul_right]
    change p.1 * ⟪scaledStereographicEmbedding v q, fderiv ℝ (scaledStereographicEmbedding v) q
      (e (firstCoordinateProjection (Pi.single i 1)))⟫_ℝ = 0
    rw [scaledStereographicEmbedding_fderiv_orthogonal hv, mul_zero]
  ext (i | i) (j | j)
  · cases i
    cases j
    simp only [polarTubePullbackMetric, Matrix.of_apply, polarTubeMap_fderiv_radial hv, hRadial, hUnit, ξ, q, p,
      collarCoordinateMetric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
  · cases i
    exact (by simpa only [polarTubePullbackMetric, Matrix.of_apply, polarTubeMap_fderiv_radial hv,
      polarTubeMap_fderiv_slice hv, collarCoordinateMetric, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using hCross j)
  · cases j
    simp only [polarTubePullbackMetric, Matrix.of_apply, polarTubeMap_fderiv_radial hv, polarTubeMap_fderiv_slice hv,
      collarCoordinateMetric, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [hSymm]
    exact hCross i
  · simp only [polarTubePullbackMetric, Matrix.of_apply, polarTubeMap_fderiv_slice hv, collarCoordinateMetric,
      Matrix.fromBlocks_apply₂₂, polarTubeSlicePullbackMetric, polarTubeMap]

end

end Uniruledness.AbelianCover
