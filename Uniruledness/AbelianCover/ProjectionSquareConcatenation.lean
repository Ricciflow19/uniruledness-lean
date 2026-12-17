import Uniruledness.AbelianCover.ProjectionSquareBoundaryFrame

/-! Concatenating two projection squares along their vertical sides
concatenates the boundary frame loops and multiplies their signs. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology unitInterval

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] {b : Y}

private def squareEdge (f : C(I × I, Y)) (h₀ : ∀ s, f (s, 0) = b) (h₁ : ∀ s, f (s, 1) = b)
    (s : I) : Path b b where
  toFun t := f (s, t)
  continuous_toFun := f.continuous.comp (continuous_const.prodMk continuous_id)
  source' := h₀ s
  target' := h₁ s

private theorem squareEdge_continuous (f : C(I × I, Y)) (h₀ : ∀ s, f (s, 0) = b)
    (h₁ : ∀ s, f (s, 1) = b) : Continuous (squareEdge f h₀ h₁) :=
  Path.continuous_uncurry_iff.mp f.continuous

private def squareConcat (f g : C(I × I, Y))
    (hf₀ : ∀ s, f (s, 0) = b) (hf₁ : ∀ s, f (s, 1) = b)
    (hg₀ : ∀ s, g (s, 0) = b) (hg₁ : ∀ s, g (s, 1) = b) : C(I × I, Y) where
  toFun z := ((squareEdge f hf₀ hf₁ z.1).trans (squareEdge g hg₀ hg₁ z.1)) z.2
  continuous_toFun := Path.continuous_uncurry_iff.mpr
    (Path.continuous_trans.comp ((squareEdge_continuous f hf₀ hf₁).prodMk (squareEdge_continuous g hg₀ hg₁)))

private theorem pathTrans_projIcc {a b c : Y} (p : Path a b) (q : Path b c) (t : I) :
    p.trans q t = if t.val ≤ 1 / 2 then p (projIcc 0 1 zero_le_one (2 * t.val))
      else q (projIcc 0 1 zero_le_one (2 * t.val - 1)) := by
  rw [Path.trans_apply]
  split_ifs with h
  · congr 1
    exact (projIcc_of_mem zero_le_one ⟨by linarith [t.property.1], by linarith⟩).symm
  · congr 1
    exact (projIcc_of_mem zero_le_one ⟨by linarith [lt_of_not_ge h], by linarith [t.property.2]⟩).symm

private theorem squareConcat_apply (f g : C(I × I, Y))
    (hf₀ : ∀ s, f (s, 0) = b) (hf₁ : ∀ s, f (s, 1) = b)
    (hg₀ : ∀ s, g (s, 0) = b) (hg₁ : ∀ s, g (s, 1) = b) (s t : I) :
    squareConcat f g hf₀ hf₁ hg₀ hg₁ (s, t) =
      if t.val ≤ 1 / 2 then f (s, projIcc 0 1 zero_le_one (2 * t.val))
      else g (s, projIcc 0 1 zero_le_one (2 * t.val - 1)) := by
  change Path.trans (squareEdge f hf₀ hf₁ s) (squareEdge g hg₀ hg₁ s) t = _
  exact pathTrans_projIcc _ _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

set_option maxHeartbeats 3000000 in
/-- Concatenate two based projection squares along the edge coordinate. -/
def BasedProjectionSquare.concat {P₀ : E →L[ℝ] E} {r : ℕ}
    (P Q : BasedProjectionSquare P₀ r) : BasedProjectionSquare P₀ r := by
  let T : C(I × I, E →L[ℝ] E) := squareConcat P.projector Q.projector P.left P.right Q.left Q.right
  have h₁ (s t : I) (ht : t.val ≤ 1 / 2) :
      T (s, t) = P.projector (s, projIcc 0 1 zero_le_one (2 * t.val)) :=
    (squareConcat_apply P.projector Q.projector P.left P.right Q.left Q.right s t).trans (ite_eq_left ht)
  have h₂ (s t : I) (ht : ¬ t.val ≤ 1 / 2) :
      T (s, t) = Q.projector (s, projIcc 0 1 zero_le_one (2 * t.val - 1)) :=
    (squareConcat_apply P.projector Q.projector P.left P.right Q.left Q.right s t).trans (ite_eq_right ht)
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ w
    change T (s, t) (T (s, t) w) = T (s, t) w
    by_cases ht : t.val ≤ 1 / 2
    · rw [h₁ s t ht]
      exact P.idempotent _ w
    · rw [h₂ s t ht]
      exact Q.idempotent _ w
  · rintro ⟨s, t⟩
    let d (L : E →L[ℝ] E) := Module.finrank ℝ L.toLinearMap.range
    change d (T (s, t)) = r
    by_cases ht : t.val ≤ 1 / 2
    · exact (congrArg d (h₁ s t ht)).trans (P.rank (s, projIcc 0 1 zero_le_one (2 * t.val)))
    · exact (congrArg d (h₂ s t ht)).trans (Q.rank (s, projIcc 0 1 zero_le_one (2 * t.val - 1)))
  · intro t
    by_cases ht : t.val ≤ 1 / 2
    · exact (h₁ 0 t ht).trans (P.bottom _)
    · exact (h₂ 0 t ht).trans (Q.bottom _)
  · intro t
    by_cases ht : t.val ≤ 1 / 2
    · exact (h₁ 1 t ht).trans (P.top _)
    · exact (h₂ 1 t ht).trans (Q.top _)
  · intro s
    exact ((squareEdge P.projector P.left P.right s).trans (squareEdge Q.projector Q.left Q.right s)).source
  · intro s
    exact ((squareEdge P.projector P.left P.right s).trans (squareEdge Q.projector Q.left Q.right s)).target

omit [FiniteDimensional ℝ E] in
/-- Projector values of the concatenation in the two half-squares. -/
theorem BasedProjectionSquare.concat_projector {P₀ : E →L[ℝ] E} {r : ℕ}
    (P Q : BasedProjectionSquare P₀ r) (s t : I) :
    (P.concat Q).projector (s, t) =
      if t.val ≤ 1 / 2 then P.projector (s, projIcc 0 1 zero_le_one (2 * t.val))
      else Q.projector (s, projIcc 0 1 zero_le_one (2 * t.val - 1)) :=
  squareConcat_apply _ _ _ _ _ _ _ _

set_option maxHeartbeats 3000000 in
/-- Frames agreeing with the base frame along both vertical sides
concatenate to a frame of the concatenated square. -/
def ProjectionSquareFrame.concat {P₀ : E →L[ℝ] E}
    {P Q : BasedProjectionSquare P₀ (Fintype.card J)} {v : J → E}
    (F : ProjectionSquareFrame P v) (G : ProjectionSquareFrame Q v) : ProjectionSquareFrame (P.concat Q) v := by
  let T := squareConcat F.frame G.frame F.left F.right G.left G.right
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩
    simp only [T, squareConcat_apply]
    split_ifs
    · exact F.orthonormal (s, projIcc 0 1 zero_le_one (2 * t.val))
    · exact G.orthonormal (s, projIcc 0 1 zero_le_one (2 * t.val - 1))
  · rintro ⟨s, t⟩
    simp only [T, squareConcat_apply, BasedProjectionSquare.concat_projector]
    split_ifs
    · exact F.span_eq (s, projIcc 0 1 zero_le_one (2 * t.val))
    · exact G.span_eq (s, projIcc 0 1 zero_le_one (2 * t.val - 1))
  · intro t
    simp only [T, squareConcat_apply, F.bottom, G.bottom, ite_self]
  · intro s
    exact ((squareEdge F.frame F.left F.right s).trans (squareEdge G.frame G.left G.right s)).source
  · intro s
    exact ((squareEdge F.frame F.left F.right s).trans (squareEdge G.frame G.left G.right s)).target

private abbrev Coord := EuclideanSpace ℝ J
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))

local instance projectionSquareConcatenationNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance projectionSquareConcatenationNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

/-- Concatenating projection frames concatenates their top-edge
rotation loops. -/
theorem ProjectionSquareFrame.concat_topLoop {P₀ : E →L[ℝ] E}
    {P Q : BasedProjectionSquare P₀ (Fintype.card J)} {v : J → E}
    (F : ProjectionSquareFrame P v) (G : ProjectionSquareFrame Q v) :
    (F.concat G).topLoop = F.topLoop.trans G.topLoop := by
  apply DFunLike.ext
  intro t
  rw [pathTrans_projIcc]
  apply Subtype.ext
  change orthonormalFrameCoordinateMap v (squareConcat F.frame G.frame F.left F.right G.left G.right (1, t)) = _
  rw [squareConcat_apply]
  split_ifs <;> rfl

/-- The boundary Spin signs multiply under concatenation of projection squares. -/
theorem ProjectionSquareFrame.concat_topLoop_spinSign {P₀ : E →L[ℝ] E}
    {P Q : BasedProjectionSquare P₀ (Fintype.card J)} {v : J → E}
    (F : ProjectionSquareFrame P v) (G : ProjectionSquareFrame Q v)
    (u : sphere (0 : Coord (J := J)) 1) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk (F.concat G).topLoop)) =
      euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk G.topLoop)) *
        euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk F.topLoop)) := by
  rw [F.concat_topLoop G, Path.Homotopic.Quotient.mk_trans]
  exact map_mul _ _ _

end

end Uniruledness.AbelianCover
