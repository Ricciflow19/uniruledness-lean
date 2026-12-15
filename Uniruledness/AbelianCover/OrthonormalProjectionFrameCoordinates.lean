import Uniruledness.AbelianCover.ContinuousOrthonormalProjectionFrames
import Uniruledness.AbelianCover.EuclideanRotationGroup

/-! Continuous change-of-basis operators for orthonormal frames
spanning the same range, with the usual composition law. -/

namespace Uniruledness.AbelianCover

open Function Matrix Module Set Submodule Topology
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

private abbrev C (J : Type*) := EuclideanSpace ℝ J

/-- The coordinate matrix expressing the columns of `w` in frame `v`. -/
def orthonormalFrameCoordinateMap (v w : J → E) : C J →L[ℝ] C J :=
  (Matrix.toEuclideanLin (Matrix.of fun i j => ⟪v i, w j⟫_ℝ)).toContinuousLinearMap

private def frameInSpan (V : Submodule ℝ E) (v : J → E) (h : Submodule.span ℝ (range v) = V) : J → V :=
  fun j => ⟨v j, h ▸ Submodule.subset_span (mem_range_self j)⟩

omit [Fintype J] in
private theorem frameInSpan_orthonormal (V : Submodule ℝ E) (v : J → E)
    (h : Submodule.span ℝ (range v) = V) (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (frameInSpan V v h) := by
  rw [orthonormal_iff_ite] at hv ⊢
  exact hv

omit [Fintype J] [DecidableEq J] in
private theorem frameInSpan_spans (V : Submodule ℝ E) (v : J → E)
    (h : Submodule.span ℝ (range v) = V) : Submodule.span ℝ (range (frameInSpan V v h)) = ⊤ := by
  apply Submodule.map_injective_of_injective V.injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top, ← range_comp]
  exact h

private def frameBasisInSpan (V : Submodule ℝ E) (v : J → E)
    (h : Submodule.span ℝ (range v) = V) (hv : Orthonormal ℝ v) : OrthonormalBasis J ℝ V :=
  OrthonormalBasis.mk (frameInSpan_orthonormal V v h hv) (frameInSpan_spans V v h).ge

private theorem frameBasisInSpan_val (V : Submodule ℝ E) (v : J → E)
    (h : Submodule.span ℝ (range v) = V) (hv : Orthonormal ℝ v) (j : J) :
    (frameBasisInSpan V v h hv j).val = v j := by
  change (OrthonormalBasis.mk (frameInSpan_orthonormal V v h hv) (frameInSpan_spans V v h).ge j).val = v j
  rw [OrthonormalBasis.coe_mk]
  rfl

/-- The isometric synthesis map of an orthonormal frame into its
ambient space. -/
def orthonormalFrameSynthesis (v : J → E) (hv : Orthonormal ℝ v) : C J →ₗᵢ[ℝ] E :=
  (Submodule.span ℝ (range v)).subtypeₗᵢ.comp ((frameBasisInSpan _ v rfl hv).repr.symm.toLinearIsometry)

theorem orthonormalFrameSynthesis_apply (v : J → E) (hv : Orthonormal ℝ v) (x : C J) :
    orthonormalFrameSynthesis v hv x = ∑ j, x j • v j := by
  let B := frameBasisInSpan (Submodule.span ℝ (range v)) v rfl hv
  change (B.repr.symm x).val = _
  rw [← B.sum_repr_symm]
  change (Submodule.span ℝ (range v)).subtype (∑ j, x j • B j) = _
  simp [Finset.sum_congr, B, frameBasisInSpan_val]

theorem orthonormalFrameSynthesis_mem_span (v : J → E) (hv : Orthonormal ℝ v) (x : C J) :
    orthonormalFrameSynthesis v hv x ∈ Submodule.span ℝ (range v) :=
  ((frameBasisInSpan _ v rfl hv).repr.symm x).property

/-- Inner products with an orthonormal frame give the coordinates of
vectors in its span. -/
theorem orthonormalFrameSynthesis_inner (v : J → E) (hv : Orthonormal ℝ v)
    (x : E) (hx : x ∈ Submodule.span ℝ (range v)) :
    orthonormalFrameSynthesis v hv (WithLp.toLp 2 (fun j => ⟪v j, x⟫_ℝ)) = x := by
  let B := frameBasisInSpan (Submodule.span ℝ (range v)) v rfl hv
  have hCoord : WithLp.toLp 2 (fun j => ⟪v j, x⟫_ℝ) = B.repr ⟨x, hx⟩ := by
    ext j
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪v j, x⟫_ℝ = ⟪(B j).val, x⟫_ℝ
    rw [frameBasisInSpan_val]
  rw [hCoord]
  exact congrArg Subtype.val (B.repr.symm_apply_apply ⟨x, hx⟩)

private theorem orthonormalFrameCoordinateMap_eq_repr {V : Submodule ℝ E} {v w : J → E}
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (hV : Submodule.span ℝ (range v) = V) (hW : Submodule.span ℝ (range w) = V) :
    orthonormalFrameCoordinateMap v w =
      ((frameBasisInSpan V w hW hw).repr.symm.trans (frameBasisInSpan V v hV hv).repr).toContinuousLinearEquiv.toContinuousLinearMap := by
  let B := frameBasisInSpan V v hV hv
  let D := frameBasisInSpan V w hW hw
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun J ℝ).toBasis.ext
  intro j
  ext i
  change (Matrix.toEuclideanLin (Matrix.of fun i j => ⟪v i, w j⟫_ℝ)
    ((EuclideanSpace.basisFun J ℝ).toBasis j)) i = (B.repr (D.repr.symm ((EuclideanSpace.basisFun J ℝ).toBasis j))) i
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self]
  simp [OrthonormalBasis.repr_apply_apply, frameBasisInSpan_val, B, D, Pi.single_apply, mul_ite]

/-- Coordinate changes between orthonormal bases of the same
subspace are isometries. -/
theorem orthonormalFrameCoordinateMap_isometry {v w : J → E}
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : Submodule.span ℝ (range v) = Submodule.span ℝ (range w)) :
    Isometry (orthonormalFrameCoordinateMap v w) := by
  rw [orthonormalFrameCoordinateMap_eq_repr hv hw h rfl]
  exact ((frameBasisInSpan _ w rfl hw).repr.symm.trans (frameBasisInSpan _ v h hv).repr).isometry

/-- A frame's coordinate change to itself is the identity. -/
theorem orthonormalFrameCoordinateMap_self {v : J → E} (hv : Orthonormal ℝ v) :
    orthonormalFrameCoordinateMap v v = 1 := by
  rw [orthonormalFrameCoordinateMap_eq_repr hv hv rfl rfl]
  apply ContinuousLinearMap.ext
  intro x
  exact (frameBasisInSpan _ v rfl hv).repr.apply_symm_apply x

/-- Coordinate changes compose as expected for three frames of a
common subspace. -/
theorem orthonormalFrameCoordinateMap_comp {V : Submodule ℝ E} {u v w : J → E}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (hU : Submodule.span ℝ (range u) = V) (hV : Submodule.span ℝ (range v) = V)
    (hW : Submodule.span ℝ (range w) = V) :
    orthonormalFrameCoordinateMap u v * orthonormalFrameCoordinateMap v w = orthonormalFrameCoordinateMap u w := by
  rw [orthonormalFrameCoordinateMap_eq_repr hu hv hU hV,
    orthonormalFrameCoordinateMap_eq_repr hv hw hV hW, orthonormalFrameCoordinateMap_eq_repr hu hw hU hW]
  apply ContinuousLinearMap.ext
  intro x
  change (frameBasisInSpan V u hU hu).repr ((frameBasisInSpan V v hV hv).repr.symm
    ((frameBasisInSpan V v hV hv).repr ((frameBasisInSpan V w hW hw).repr.symm x))) =
    (frameBasisInSpan V u hU hu).repr ((frameBasisInSpan V w hW hw).repr.symm x)
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Coordinate changes depend continuously on the two frames in the
operator norm. -/
theorem orthonormalFrameCoordinateMap_continuous {X : Type*} [TopologicalSpace X]
    {v w : X → J → E} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => orthonormalFrameCoordinateMap (v x) (w x)) := by
  let entries : (J → J → ℝ) →ₗ[ℝ] Matrix J J ℝ :=
    { toFun := Matrix.of
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let M : (J → J → ℝ) →ₗ[ℝ] (C J →L[ℝ] C J) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toEuclideanLin.toLinearMap.comp entries)
  exact M.continuous_of_finiteDimensional.comp (continuous_pi fun i => continuous_pi fun j =>
    (continuous_pi_iff.mp hv i).inner (continuous_pi_iff.mp hw j))

/-- Change the columns of a frame by an operator on its Euclidean
coordinate space. -/
def transformOrthonormalFrame (v : J → E) (T : C J →L[ℝ] C J) : J → E :=
  fun j => ∑ i, (T (EuclideanSpace.single j 1)) i • v i

private theorem transformOrthonormalFrame_eq_repr {V : Submodule ℝ E} {v : J → E}
    (hv : Orthonormal ℝ v) (hV : Submodule.span ℝ (range v) = V)
    (T : C J →L[ℝ] C J) (j : J) :
    transformOrthonormalFrame v T j =
      ((frameBasisInSpan V v hV hv).repr.symm (T (EuclideanSpace.single j 1))).val := by
  let B := frameBasisInSpan V v hV hv
  rw [← B.sum_repr_symm (T (EuclideanSpace.single j 1))]
  change transformOrthonormalFrame v T j = V.subtype (∑ i, (T (EuclideanSpace.single j 1)) i • B i)
  simp [transformOrthonormalFrame, B, frameBasisInSpan_val]

/-- Transforming an orthonormal frame by a coordinate-space
isometry gives an orthonormal frame. -/
theorem transformOrthonormalFrame_orthonormal {v : J → E} (hv : Orthonormal ℝ v)
    {T : C J →L[ℝ] C J} (hT : Isometry T) : Orthonormal ℝ (transformOrthonormalFrame v T) := by
  let V := Submodule.span ℝ (range v)
  let B := frameBasisInSpan V v rfl hv
  let L : C J →ₗᵢ[ℝ] C J := ⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩
  have h := ((EuclideanSpace.basisFun J ℝ).orthonormal.comp_linearIsometry L).comp_linearIsometry
    (V.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry)
  convert h using 1
  funext j
  rw [transformOrthonormalFrame_eq_repr hv (V := V) rfl, Function.comp_apply, Function.comp_apply,
    EuclideanSpace.basisFun_apply]
  rfl

/-- An isometric change of columns leaves the spanned subspace the same. -/
theorem transformOrthonormalFrame_span [FiniteDimensional ℝ E] {v : J → E} (hv : Orthonormal ℝ v)
    {T : C J →L[ℝ] C J} (hT : Isometry T) :
    Submodule.span ℝ (range (transformOrthonormalFrame v T)) = Submodule.span ℝ (range v) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [transformOrthonormalFrame_eq_repr hv rfl]
    exact Subtype.property _
  · rw [finrank_span_eq_card hv.linearIndependent,
      finrank_span_eq_card (transformOrthonormalFrame_orthonormal hv hT).linearIndependent]

@[simp] theorem transformOrthonormalFrame_one (v : J → E) : transformOrthonormalFrame v 1 = v := by
  funext j
  change ∑ i, (Pi.single j (1 : ℝ) : J → ℝ) i • v i = v j
  rw [← Fintype.linearCombination_apply, Fintype.linearCombination_apply_single, one_smul]

/-- Changing to the coordinates of a second orthonormal frame gives
that second frame. -/
theorem transformOrthonormalFrame_coordinateMap {v w : J → E} (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : Submodule.span ℝ (range v) = Submodule.span ℝ (range w)) :
    transformOrthonormalFrame v (orthonormalFrameCoordinateMap v w) = w := by
  funext j
  rw [orthonormalFrameCoordinateMap_eq_repr hv hw h rfl, transformOrthonormalFrame_eq_repr hv h]
  let B := frameBasisInSpan (Submodule.span ℝ (range w)) v h hv
  let D := frameBasisInSpan (Submodule.span ℝ (range w)) w rfl hw
  change (B.repr.symm (B.repr (D.repr.symm (EuclideanSpace.single j 1)))).val = w j
  rw [B.repr.symm_apply_apply, ← D.repr_self j, D.repr.symm_apply_apply]
  exact frameBasisInSpan_val _ w rfl hw j

/-- A continuous coordinate change of a continuous frame remains continuous. -/
theorem continuous_transformOrthonormalFrame {X : Type*} [TopologicalSpace X]
    {v : X → J → E} {T : X → C J →L[ℝ] C J} (hv : Continuous v) (hT : Continuous T) :
    Continuous (fun x => transformOrthonormalFrame (v x) (T x)) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  have h := hT.clm_apply (continuous_const (y := EuclideanSpace.single j (1 : ℝ)))
  let evaluate : C J →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (J → ℝ)).toLinearMap
  exact (evaluate.continuous_of_finiteDimensional.comp h).smul (continuous_pi_iff.mp hv i)

/-- The orthogonal projection onto the span of a finite orthonormal
frame is the sum of its rank-one orthogonal projections. -/
theorem orthonormalFrame_starProjection_eq_sum {v : J → E} (hv : Orthonormal ℝ v) :
    let V := Submodule.span ℝ (range v)
    letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range v)
    V.starProjection = ∑ i, InnerProductSpace.rankOne ℝ (v i) (v i) := by
  intro V
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range v)
  let B := frameBasisInSpan V v rfl hv
  rw [B.starProjection_eq_sum_rankOne]
  apply Finset.sum_congr rfl
  intro i _
  simp [B, frameBasisInSpan_val]

/-- In an orthonormal frame, the coordinate comparison recovers the
isometry used to change the columns. -/
theorem orthonormalFrameCoordinateMap_transform [FiniteDimensional ℝ E] {v : J → E}
    (hv : Orthonormal ℝ v) {T : C J →L[ℝ] C J} (hT : Isometry T) :
    orthonormalFrameCoordinateMap v (transformOrthonormalFrame v T) = T := by
  let w := transformOrthonormalFrame v T
  let V := Submodule.span ℝ (range v)
  let B := frameBasisInSpan V v rfl hv
  have hw : Orthonormal ℝ w := transformOrthonormalFrame_orthonormal hv hT
  have hSpan : Submodule.span ℝ (range w) = V := transformOrthonormalFrame_span hv hT
  have hW := transformOrthonormalFrame_coordinateMap hv hw hSpan.symm
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun J ℝ).toBasis.ext
  intro j
  rw [show (EuclideanSpace.basisFun J ℝ).toBasis j = EuclideanSpace.single j 1 by simp [EuclideanSpace.basisFun_apply]]
  change (orthonormalFrameCoordinateMap v w) (EuclideanSpace.single j 1) = T (EuclideanSpace.single j 1)
  apply B.repr.symm.injective
  apply Subtype.ext
  change ((B.repr.symm ((orthonormalFrameCoordinateMap v w) (EuclideanSpace.single j 1)) : V) : E) =
    ((B.repr.symm (T (EuclideanSpace.single j 1)) : V) : E)
  rw [← transformOrthonormalFrame_eq_repr hv (V := V) rfl, ← transformOrthonormalFrame_eq_repr hv (V := V) rfl, hW]

end

end Uniruledness.AbelianCover
