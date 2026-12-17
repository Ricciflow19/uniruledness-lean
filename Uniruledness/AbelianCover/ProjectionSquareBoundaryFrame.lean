import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates
import Uniruledness.AbelianCover.EuclideanSpinClutchingSquare

/-! Orthonormal frames over a square of constant-rank projections
produce a based rotation loop on the remaining edge. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Submodule Topology unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A square of rank-`r` projections whose boundary is the constant
projection `P₀`. Self-adjointness is not needed for the frame construction. -/
structure BasedProjectionSquare (P₀ : E →L[ℝ] E) (r : ℕ) where
  projector : C(I × I, E →L[ℝ] E)
  idempotent : ∀ z w, projector z (projector z w) = projector z w
  rank : ∀ z, Module.finrank ℝ (projector z).toLinearMap.range = r
  bottom : ∀ t, projector (0, t) = P₀
  top : ∀ t, projector (1, t) = P₀
  left : ∀ s, projector (s, 0) = P₀
  right : ∀ s, projector (s, 1) = P₀

/-- An orthonormal frame of the ranges, agreeing with the initial
frame along the bottom and vertical sides. -/
structure ProjectionSquareFrame {P₀ : E →L[ℝ] E}
    (P : BasedProjectionSquare P₀ (Fintype.card J)) (b : J → E) where
  frame : C(I × I, J → E)
  orthonormal : ∀ z, Orthonormal ℝ (frame z)
  span_eq : ∀ z, Submodule.span ℝ (range (frame z)) = (P.projector z).toLinearMap.range
  bottom : ∀ t, frame (0, t) = b
  left : ∀ s, frame (s, 0) = b
  right : ∀ s, frame (s, 1) = b

/-- Transport constructs an orthonormal frame of the square agreeing
with a specified orthonormal basis of the base range on three sides. -/
theorem projectionSquareFrame_exists {P₀ : E →L[ℝ] E} (P : BasedProjectionSquare P₀ (Fintype.card J))
    (b : J → E) (hb : Orthonormal ℝ b) (hSpan : Submodule.span ℝ (range b) = P₀.toLinearMap.range) :
    Nonempty (ProjectionSquareFrame P b) := by
  have hFix (i : J) : P₀ (b i) = b i := by
    have hi : b i ∈ P₀.toLinearMap.range := hSpan ▸ Submodule.subset_span (mem_range_self i)
    obtain ⟨v, hv⟩ := hi
    rw [← hv]
    change P₀ (P₀ v) = P₀ v
    rw [← P.bottom (0 : I)]
    exact P.idempotent _ v
  obtain ⟨F, hO, hF, hBottom, hConst⟩ := continuous_orthonormal_frame_transport_of_projection_homotopy
    P.projector P.idempotent (ContinuousMap.const I b) (fun _ => hb)
    (fun t j => by rw [P.bottom]; exact hFix j)
  refine ⟨⟨F, hO, ?_, hBottom, ?_, ?_⟩⟩
  · intro z
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact ⟨F z j, hF z j⟩
    · rw [P.rank, finrank_span_eq_card (hO z).linearIndependent]
  · intro s
    exact hConst 0 (fun t => (P.left t).trans (P.left 0).symm) s
  · intro s
    exact hConst 1 (fun t => (P.right t).trans (P.right 0).symm) s

private abbrev Coord := EuclideanSpace ℝ J
private abbrev ToRotation := EuclideanRotationSpace (Coord (J := J))
private abbrev S := spinGroup (negativeInnerProductForm (Coord (J := J)))
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))
private abbrev identityRotation := euclideanSpinProjection (1 : S (J := J))

local instance projectionSquareBoundaryFrameNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance projectionSquareBoundaryFrameNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

omit [DecidableEq J] in
private theorem identityRotation_eq_one : identityRotation (J := J) = 1 :=
  map_one euclideanSpinProjectionHom

omit [FiniteDimensional ℝ E] [DecidableEq J] in
private theorem ProjectionSquareFrame.initial_orthonormal {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F : ProjectionSquareFrame P b) :
    Orthonormal ℝ b := F.bottom 0 ▸ F.orthonormal (0, 0)

omit [FiniteDimensional ℝ E] [DecidableEq J] in
private theorem ProjectionSquareFrame.initial_span {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F : ProjectionSquareFrame P b) :
    Submodule.span ℝ (range b) = P₀.toLinearMap.range := by
  have h := F.span_eq (0, 0)
  rwa [F.bottom, P.bottom] at h

/-- The rotation comparing the top-edge frame with the fixed frame
of the base range. -/
def ProjectionSquareFrame.topRotation {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F : ProjectionSquareFrame P b) :
    C(I, ToRotation (J := J)) := by
  let T : C(I, Coord →L[ℝ] Coord) := ⟨fun t => orthonormalFrameCoordinateMap b (F.frame (1, t)),
    orthonormalFrameCoordinateMap_continuous continuous_const
      (F.frame.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have h0 : T 0 = 1 := by
    change orthonormalFrameCoordinateMap b (F.frame (1, 0)) = 1
    rw [F.left, orthonormalFrameCoordinateMap_self F.initial_orthonormal]
  refine continuousRotationsOfIsometries T (fun t => ?_) 0 (by rw [h0]; exact LinearMap.det_id)
  apply orthonormalFrameCoordinateMap_isometry F.initial_orthonormal (F.orthonormal _)
  rw [F.initial_span, F.span_eq, P.top]

/-- The comparison on the top edge is a based loop of rotations. -/
def ProjectionSquareFrame.topLoop {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F : ProjectionSquareFrame P b) :
    Path (identityRotation (J := J)) (identityRotation (J := J)) where
  toContinuousMap := F.topRotation
  source' := by
    apply Subtype.ext
    change orthonormalFrameCoordinateMap b (F.frame (1, 0)) = (identityRotation (J := J)).val
    rw [F.left, identityRotation_eq_one, orthonormalFrameCoordinateMap_self F.initial_orthonormal]
    rfl
  target' := by
    apply Subtype.ext
    change orthonormalFrameCoordinateMap b (F.frame (1, 1)) = (identityRotation (J := J)).val
    rw [F.right, identityRotation_eq_one, orthonormalFrameCoordinateMap_self F.initial_orthonormal]
    rfl

/-- The coordinate change between two extended frames is a rotation
at each point of the square. -/
def ProjectionSquareFrame.gauge {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F G : ProjectionSquareFrame P b) :
    C(I × I, ToRotation (J := J)) := by
  let T : C(I × I, Coord →L[ℝ] Coord) := ⟨fun z => orthonormalFrameCoordinateMap (F.frame z) (G.frame z),
    orthonormalFrameCoordinateMap_continuous F.frame.continuous G.frame.continuous⟩
  have h0 : T (0, 0) = 1 := by
    change orthonormalFrameCoordinateMap (F.frame (0, 0)) (G.frame (0, 0)) = 1
    rw [F.bottom, G.bottom, orthonormalFrameCoordinateMap_self F.initial_orthonormal]
  refine continuousRotationsOfIsometries T (fun z => ?_) (0, 0) (by rw [h0]; exact LinearMap.det_id)
  exact orthonormalFrameCoordinateMap_isometry (F.orthonormal z) (G.orthonormal z)
    ((F.span_eq z).trans (G.span_eq z).symm)

omit [FiniteDimensional ℝ E] in
private theorem ProjectionSquareFrame.gauge_eq_one_of_eq {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F G : ProjectionSquareFrame P b)
    (z : I × I) (h : F.frame z = G.frame z) : F.gauge G z = identityRotation (J := J) := by
  apply Subtype.ext
  change orthonormalFrameCoordinateMap (F.frame z) (G.frame z) = (identityRotation (J := J)).val
  rw [← h, orthonormalFrameCoordinateMap_self (F.orthonormal z), identityRotation_eq_one]
  rfl

private def ProjectionSquareFrame.gaugeLoop {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F G : ProjectionSquareFrame P b) :
    Path (identityRotation (J := J)) (identityRotation (J := J)) where
  toFun t := F.gauge G (1, t)
  continuous_toFun := (F.gauge G).continuous.comp (continuous_const.prodMk continuous_id)
  source' := F.gauge_eq_one_of_eq G (1, 0) ((F.left 1).trans (G.left 1).symm)
  target' := F.gauge_eq_one_of_eq G (1, 1) ((F.right 1).trans (G.right 1).symm)

private theorem ProjectionSquareFrame.gaugeLoop_fills {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F G : ProjectionSquareFrame P b) :
    ∃ H : C(I × I, ToRotation (J := J)),
      (∀ t, H (0, t) = F.gaugeLoop G t) ∧ (∀ t, H (1, t) = identityRotation (J := J)) ∧
      (∀ s, H (s, 0) = identityRotation (J := J)) ∧ (∀ s, H (s, 1) = identityRotation (J := J)) := by
  let H : C(I × I, ToRotation (J := J)) := (F.gauge G).comp
    ⟨fun z => (unitInterval.symm z.1, z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨H, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · change F.gauge G (unitInterval.symm 0, t) = F.gauge G (1, t)
    rw [unitInterval.symm_zero]
  · change F.gauge G (unitInterval.symm 1, t) = identityRotation (J := J)
    rw [unitInterval.symm_one]
    exact F.gauge_eq_one_of_eq G _ ((F.bottom t).trans (G.bottom t).symm)
  · exact F.gauge_eq_one_of_eq G _ ((F.left _).trans (G.left _).symm)
  · exact F.gauge_eq_one_of_eq G _ ((F.right _).trans (G.right _).symm)

private theorem ProjectionSquareFrame.topLoop_change {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F G : ProjectionSquareFrame P b) :
    euclideanRotationLoopMul F.topLoop (F.gaugeLoop G) = G.topLoop := by
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  change orthonormalFrameCoordinateMap b (F.frame (1, t)) *
    orthonormalFrameCoordinateMap (F.frame (1, t)) (G.frame (1, t)) = orthonormalFrameCoordinateMap b (G.frame (1, t))
  exact orthonormalFrameCoordinateMap_comp F.initial_orthonormal (F.orthonormal _) (G.orthonormal _)
    F.initial_span ((F.span_eq (1, t)).trans (congrArg (fun L : E →L[ℝ] E => L.toLinearMap.range) (P.top t)))
    ((G.span_eq (1, t)).trans (congrArg (fun L : E →L[ℝ] E => L.toLinearMap.range) (P.top t)))

/-- The Spin sign of the top transition does not depend on the
choice of orthonormal frame extending over the square. -/
theorem ProjectionSquareFrame.topLoop_spinSign_eq {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F G : ProjectionSquareFrame P b)
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk F.topLoop)) =
      euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk G.topLoop)) := by
  have hRank : 3 ≤ Module.finrank ℝ (Coord (J := J)) := by rwa [finrank_euclideanSpace]
  have h := (euclideanSpinLoopSign_eq_one_iff_fills_square u hRank
    (F.gaugeLoop G)).mpr (F.gaugeLoop_fills G)
  rw [← F.topLoop_change G, euclideanSpinLoopSign_mul_loops, h, mul_one]

/-- Trivial Spin sign is equivalent to the existence of an
orthonormal frame that agrees with the base frame on all four sides. -/
theorem ProjectionSquareFrame.topLoop_spinSign_eq_one_iff_relative_frame {P₀ : E →L[ℝ] E}
    {P : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E} (F : ProjectionSquareFrame P b)
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk F.topLoop)) = 1 ↔
      ∃ G : ProjectionSquareFrame P b, ∀ t, G.frame (1, t) = b := by
  have hRank : 3 ≤ Module.finrank ℝ (Coord (J := J)) := by rwa [finrank_euclideanSpace]
  constructor
  · intro h
    obtain ⟨H, hStart, hEnd, hLeft, hRight⟩ := (euclideanSpinLoopSign_eq_one_iff_fills_square u hRank F.topLoop).mp h
    let T : C(I × I, ToRotation (J := J)) := (H.comp
      ⟨fun z => (unitInterval.symm z.1, z.2), (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩)⁻¹
    let G : ProjectionSquareFrame P b :=
      { frame := ⟨fun z => transformOrthonormalFrame (F.frame z) (T z).val,
          continuous_transformOrthonormalFrame F.frame.continuous (continuous_subtype_val.comp T.continuous)⟩
        orthonormal := fun z => transformOrthonormalFrame_orthonormal (F.orthonormal z) (T z).property.1
        span_eq := fun z => (transformOrthonormalFrame_span (F.orthonormal z) (T z).property.1).trans (F.span_eq z)
        bottom := fun t => by
          change transformOrthonormalFrame (F.frame (0, t)) ((H (unitInterval.symm 0, t))⁻¹).val = b
          rw [unitInterval.symm_zero, hEnd]
          change transformOrthonormalFrame (F.frame (0, t)) ((identityRotation (J := J))⁻¹).val = b
          rw [identityRotation_eq_one, inv_one]
          exact (transformOrthonormalFrame_one _).trans (F.bottom t)
        left := fun s => by
          change transformOrthonormalFrame (F.frame (s, 0)) ((H (unitInterval.symm s, 0))⁻¹).val = b
          rw [hLeft]
          change transformOrthonormalFrame (F.frame (s, 0)) ((identityRotation (J := J))⁻¹).val = b
          rw [identityRotation_eq_one, inv_one]
          exact (transformOrthonormalFrame_one _).trans (F.left s)
        right := fun s => by
          change transformOrthonormalFrame (F.frame (s, 1)) ((H (unitInterval.symm s, 1))⁻¹).val = b
          rw [hRight]
          change transformOrthonormalFrame (F.frame (s, 1)) ((identityRotation (J := J))⁻¹).val = b
          rw [identityRotation_eq_one, inv_one]
          exact (transformOrthonormalFrame_one _).trans (F.right s) }
    refine ⟨G, fun t => ?_⟩
    have hSpan : Submodule.span ℝ (range (F.frame (1, t))) = Submodule.span ℝ (range b) := by
      rw [F.span_eq, P.top, F.initial_span]
    have hT : (T (1, t)).val = orthonormalFrameCoordinateMap (F.frame (1, t)) b := by
      let R := F.topLoop t
      have hInv : T (1, t) = R⁻¹ := by
        change (H (unitInterval.symm 1, t))⁻¹ = _
        rw [unitInterval.symm_one, hStart]
      have hId : orthonormalFrameCoordinateMap (F.frame (1, t)) b * R.val = 1 := by
        change orthonormalFrameCoordinateMap (F.frame (1, t)) b *
          orthonormalFrameCoordinateMap b (F.frame (1, t)) = 1
        rw [orthonormalFrameCoordinateMap_comp (F.orthonormal _) F.initial_orthonormal (F.orthonormal _)
          hSpan rfl hSpan, orthonormalFrameCoordinateMap_self (F.orthonormal _)]
      rw [hInv]
      have hU : R.val * (R⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel R)
      calc
        (R⁻¹).val = (orthonormalFrameCoordinateMap (F.frame (1, t)) b * R.val) * (R⁻¹).val := by rw [hId, one_mul]
        _ = orthonormalFrameCoordinateMap (F.frame (1, t)) b := by rw [mul_assoc, hU, mul_one]
    change transformOrthonormalFrame (F.frame (1, t)) (T (1, t)).val = b
    rw [hT]
    exact transformOrthonormalFrame_coordinateMap (F.orthonormal _) F.initial_orthonormal hSpan
  · rintro ⟨G, hG⟩
    rw [F.topLoop_spinSign_eq G u hJ]
    have h : G.topLoop = Path.refl (identityRotation (J := J)) := by
      apply DFunLike.ext
      intro t
      apply Subtype.ext
      change orthonormalFrameCoordinateMap b (G.frame (1, t)) = (identityRotation (J := J)).val
      rw [hG, identityRotation_eq_one, orthonormalFrameCoordinateMap_self G.initial_orthonormal]
      rfl
    rw [h]
    exact map_one _

end

end Uniruledness.AbelianCover
