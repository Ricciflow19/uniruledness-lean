import Uniruledness.AbelianCover.ProjectionSquareBoundaryFrame

/-! The boundary Spin sign of a based projection square is invariant
under a homotopy fixed on its boundary. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Submodule Topology unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A homotopy of projection squares with the boundary held fixed.
The first coordinate is the frame transport coordinate, the second
is the homotopy parameter, and the third is the edge parameter. -/
structure BasedProjectionSquareHomotopy {P₀ : E →L[ℝ] E} {r : ℕ}
    (P Q : BasedProjectionSquare P₀ r) where
  projector : C(I × I × I, E →L[ℝ] E)
  idempotent : ∀ z w, projector z (projector z w) = projector z w
  rank : ∀ z, Module.finrank ℝ (projector z).toLinearMap.range = r
  source : ∀ s t, projector (s, 0, t) = P.projector (s, t)
  target : ∀ s t, projector (s, 1, t) = Q.projector (s, t)
  bottom : ∀ a t, projector (0, a, t) = P₀
  top : ∀ a t, projector (1, a, t) = P₀
  left : ∀ s a, projector (s, a, 0) = P₀
  right : ∀ s a, projector (s, a, 1) = P₀

private abbrev Coord := EuclideanSpace ℝ J
private abbrev S := spinGroup (negativeInnerProductForm (Coord (J := J)))
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))
private abbrev Rot := EuclideanRotationSpace (Coord (J := J))

local instance projectionSquareHomotopyNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance projectionSquareHomotopyNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

/-- Homotopic based projection squares have the same boundary Spin
sign, independent of the chosen frames at both ends. -/
theorem BasedProjectionSquareHomotopy.topLoop_spinSign_eq {P₀ : E →L[ℝ] E}
    {P Q : BasedProjectionSquare P₀ (Fintype.card J)} {b : J → E}
    (L : BasedProjectionSquareHomotopy P Q) (F : ProjectionSquareFrame P b)
    (G : ProjectionSquareFrame Q b) (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk F.topLoop)) =
      euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk G.topLoop)) := by
  have hb : Orthonormal ℝ b := F.bottom 0 ▸ F.orthonormal (0, 0)
  have hSpan : Submodule.span ℝ (range b) = P₀.toLinearMap.range := by
    have h := F.span_eq (0, 0)
    rwa [P.bottom, F.bottom] at h
  have hFix (i : J) : P₀ (b i) = b i := by
    have hi : b i ∈ P₀.toLinearMap.range := hSpan ▸ Submodule.subset_span (mem_range_self i)
    obtain ⟨v, hv⟩ := hi
    rw [← hv]
    change P₀ (P₀ v) = P₀ v
    rw [← L.bottom (0 : I) 0]
    exact L.idempotent _ v
  obtain ⟨M, hM, hFixed, hBottom, hConst⟩ := continuous_orthonormal_frame_transport_of_projection_homotopy
    L.projector L.idempotent (ContinuousMap.const (I × I) b) (fun _ => hb)
    (fun z j => by rw [L.bottom]; exact hFix j)
  have hMSpan (z : I × I × I) :
      Submodule.span ℝ (range (M z)) = (L.projector z).toLinearMap.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact ⟨M z j, hFixed z j⟩
    · rw [L.rank, finrank_span_eq_card (hM z).linearIndependent]
  let makeFrame (a : I) (P' : BasedProjectionSquare P₀ (Fintype.card J))
      (hP' : ∀ s t, L.projector (s, a, t) = P'.projector (s, t)) : ProjectionSquareFrame P' b :=
    { frame := ⟨fun z => M (z.1, a, z.2), M.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
      orthonormal := fun z => hM (z.1, a, z.2)
      span_eq := fun z => by
        change Submodule.span ℝ (range (M (z.1, a, z.2))) = _
        rw [hMSpan, hP']
      bottom := fun t => hBottom (a, t)
      left := fun s => hConst (a, 0) (fun t => (L.left t a).trans (L.left 0 a).symm) s
      right := fun s => hConst (a, 1) (fun t => (L.right t a).trans (L.right 0 a).symm) s }
  let F' := makeFrame 0 P L.source
  let G' := makeFrame 1 Q L.target
  have hAtLeft (a : I) : M (1, a, 0) = b :=
    hConst (a, 0) (fun t => (L.left t a).trans (L.left 0 a).symm) 1
  have hAtRight (a : I) : M (1, a, 1) = b :=
    hConst (a, 1) (fun t => (L.right t a).trans (L.right 0 a).symm) 1
  let T : C(I × I, Coord →L[ℝ] Coord) := ⟨fun z => orthonormalFrameCoordinateMap b (M (1, z.1, z.2)),
    orthonormalFrameCoordinateMap_continuous continuous_const
      (M.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hIso (z : I × I) : Isometry (T z) := by
    apply orthonormalFrameCoordinateMap_isometry hb (hM _)
    rw [hSpan, hMSpan, L.top]
  have hT0 : T (0, 0) = 1 := by
    change orthonormalFrameCoordinateMap b (M (1, 0, 0)) = 1
    rw [hAtLeft, orthonormalFrameCoordinateMap_self hb]
  let R : C(I × I, Rot (J := J)) := continuousRotationsOfIsometries T hIso (0, 0) (by rw [hT0]; exact LinearMap.det_id)
  have he : euclideanSpinProjection (1 : S (J := J)) = 1 := map_one euclideanSpinProjectionHom
  have hRLeft (a : I) : R (a, 0) = euclideanSpinProjection (1 : S (J := J)) := by
    apply Subtype.ext
    change orthonormalFrameCoordinateMap b (M (1, a, 0)) = (euclideanSpinProjection (1 : S (J := J))).val
    rw [hAtLeft, orthonormalFrameCoordinateMap_self hb, he]
    rfl
  have hRRight (a : I) : R (a, 1) = euclideanSpinProjection (1 : S (J := J)) := by
    apply Subtype.ext
    change orthonormalFrameCoordinateMap b (M (1, a, 1)) = (euclideanSpinProjection (1 : S (J := J))).val
    rw [hAtRight, orthonormalFrameCoordinateMap_self hb, he]
    rfl
  let H : F'.topLoop.Homotopy G'.topLoop :=
    { toContinuousMap := R
      map_zero_left := fun t => Subtype.ext rfl
      map_one_left := fun t => Subtype.ext rfl
      prop' := by
        intro a t ht
        rcases ht with ht | ht
        · subst t
          change R (a, 0) = F'.topLoop 0
          rw [hRLeft, F'.topLoop.source]
        · obtain rfl : t = 1 := ht
          change R (a, 1) = F'.topLoop 1
          rw [hRRight, F'.topLoop.target] }
  have hPath : Path.Homotopic.Quotient.mk F'.topLoop = .mk G'.topLoop := Path.Homotopic.Quotient.eq.mpr ⟨H⟩
  rw [F.topLoop_spinSign_eq F' u hJ, G.topLoop_spinSign_eq G' u hJ, hPath]

end

end Uniruledness.AbelianCover
