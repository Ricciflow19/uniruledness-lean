import Uniruledness.AbelianCover.SquareBoundaryContractionAssembly
import Uniruledness.AbelianCover.SquareGridCellInterpolation

/-! Bilinear patches in a Euclidean neighborhood retraction have
boundary contractions determined by their ordered edge vertices. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

private abbrev Square := Fin 2 → I
private abbrev SquareBoundary := (Cube.boundary (Fin 2) : Set Square)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [SimplyConnectedSpace M]

private def edgeLine (a b : E) (t : I) : E := (1 - t.val) • a + t.val • b

private theorem continuous_edgeLine (a b : E) : Continuous (edgeLine a b) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

private theorem edgeLine_self (a : E) (t : I) : edgeLine a a t = a := by
  unfold edgeLine
  rw [← add_smul, sub_add_cancel, one_smul]

/-- Select the linear segment followed by the retraction when the
segment lies in its continuous domain, and a path otherwise. -/
def retractedEdgePath {U : Set E} (r : E → M) (hr : ContinuousOn r U) (a b : E) : Path (r a) (r b) := by
  classical
  exact if h : ∀ t, edgeLine a b t ∈ U then
    { toFun := r ∘ edgeLine a b
      continuous_toFun := hr.comp_continuous (continuous_edgeLine a b) h
      source' := by simp [edgeLine, Function.comp_def]
      target' := by simp [edgeLine, Function.comp_def] }
  else PathConnectedSpace.somePath _ _

private theorem retractedEdgePath_apply {U : Set E} (r : E → M) (hr : ContinuousOn r U) {a b : E}
    (h : ∀ t, edgeLine a b t ∈ U) (t : I) : retractedEdgePath r hr a b t = r (edgeLine a b t) := by
  rw [retractedEdgePath, dite_eq_left h]
  rfl

private def chosenVertexPath (r : E → M) (w a : E) : Path (r a) (r w) := by
  classical
  exact if h : a = w then (Path.refl (r w)).cast (congrArg r h) rfl
    else PathConnectedSpace.somePath _ _

private theorem chosenVertexPath_apply_base (r : E → M) (w : E) (t : I) :
    chosenVertexPath r w w t = r w := by
  rw [chosenVertexPath, dite_eq_left rfl]
  rfl

/-- Contract a selected edge toward the base vertex along the fixed
vertex paths. An edge with both vertices equal to the base vertex
stays constant. -/
def retractedEdgeSweep {U : Set E} (r : E → M) (hr : ContinuousOn r U) (w a b : E) :
    C(I × I, M) := by
  classical
  exact if a = w ∧ b = w then ContinuousMap.const _ (r w)
    else (pathEdgeContraction (retractedEdgePath r hr a b)
      (chosenVertexPath r w a) (chosenVertexPath r w b)).homotopy.toContinuousMap

private theorem retractedEdgeSweep_zero {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b : E) (hw : w ∈ U) (t : I) :
    retractedEdgeSweep r hr w a b (0, t) = retractedEdgePath r hr a b t := by
  classical
  unfold retractedEdgeSweep
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    subst a
    subst b
    rw [retractedEdgePath_apply r hr (fun z => (edgeLine_self w z).symm ▸ hw), edgeLine_self]
    rfl
  · exact (pathEdgeContraction (retractedEdgePath r hr a b)
      (chosenVertexPath r w a) (chosenVertexPath r w b)).homotopy.apply_zero t

private theorem retractedEdgeSweep_one {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b : E) (t : I) : retractedEdgeSweep r hr w a b (1, t) = r w := by
  classical
  unfold retractedEdgeSweep
  split_ifs with h
  · rfl
  · exact (pathEdgeContraction (retractedEdgePath r hr a b)
      (chosenVertexPath r w a) (chosenVertexPath r w b)).homotopy.apply_one t

private theorem retractedEdgeSweep_left {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b : E) (t : I) :
    retractedEdgeSweep r hr w a b (t, 0) = chosenVertexPath r w a (edgeContractionClock t) := by
  classical
  unfold retractedEdgeSweep
  split_ifs with h
  · rw [h.1, chosenVertexPath_apply_base]
    rfl
  · exact (pathEdgeContraction (retractedEdgePath r hr a b)
      (chosenVertexPath r w a) (chosenVertexPath r w b)).left_track t

private theorem retractedEdgeSweep_right {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b : E) (t : I) :
    retractedEdgeSweep r hr w a b (t, 1) = chosenVertexPath r w b (edgeContractionClock t) := by
  classical
  unfold retractedEdgeSweep
  split_ifs with h
  · rw [h.2, chosenVertexPath_apply_base]
    rfl
  · exact (pathEdgeContraction (retractedEdgePath r hr a b)
      (chosenVertexPath r w a) (chosenVertexPath r w b)).right_track t

/-- The patch with the prescribed ordered corners lies in the
continuous domain of the retraction. -/
def BilinearPatchAdmissible (U : Set E) (a b c d : E) : Prop :=
  ∀ z : I × I, bilinearSquarePatch a b c d z ∈ U

private theorem bilinearSquarePatch_left (a b c d : E) (t : I) :
    bilinearSquarePatch a b c d (0, t) = edgeLine a b t := by
  simp [bilinearSquarePatch, edgeLine]

private theorem bilinearSquarePatch_right (a b c d : E) (t : I) :
    bilinearSquarePatch a b c d (1, t) = edgeLine c d t := by
  simp [bilinearSquarePatch, edgeLine]

private theorem bilinearSquarePatch_bottom (a b c d : E) (t : I) :
    bilinearSquarePatch a b c d (t, 0) = edgeLine a c t := by
  simp [bilinearSquarePatch, edgeLine]

private theorem bilinearSquarePatch_top (a b c d : E) (t : I) :
    bilinearSquarePatch a b c d (t, 1) = edgeLine b d t := by
  simp [bilinearSquarePatch, edgeLine]

/-- A bilinear patch mapped into the target via the retraction. -/
def retractedBilinearPatch {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {a b c d : E} (h : BilinearPatchAdmissible U a b c d) : C(Square, M) :=
  ⟨fun z => r (bilinearSquarePatch a b c d (z 0, z 1)),
    hr.comp_continuous (by unfold bilinearSquarePatch; fun_prop) (fun z => h (z 0, z 1))⟩

/-- The four selected edge contractions of a bilinear patch. -/
def retractedPatchEdgeSweeps {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b c d : E) : CompatibleSquareEdgeSweeps (M := M) where
  left := retractedEdgeSweep r hr w a b
  right := retractedEdgeSweep r hr w c d
  bottom := retractedEdgeSweep r hr w a c
  top := retractedEdgeSweep r hr w b d
  left_bottom t := (retractedEdgeSweep_left r hr w a b t).trans (retractedEdgeSweep_left r hr w a c t).symm
  left_top t := (retractedEdgeSweep_right r hr w a b t).trans (retractedEdgeSweep_left r hr w b d t).symm
  right_bottom t := (retractedEdgeSweep_left r hr w c d t).trans (retractedEdgeSweep_right r hr w a c t).symm
  right_top t := (retractedEdgeSweep_right r hr w c d t).trans (retractedEdgeSweep_right r hr w b d t).symm

private theorem retractedPatchBoundary_zero {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w a b c d : E} (hw : w ∈ U) (h : BilinearPatchAdmissible U a b c d) (z : SquareBoundary) :
    (retractedPatchEdgeSweeps r hr w a b c d).boundarySweep (0, z) =
      retractedBilinearPatch r hr h z.val := by
  let S := retractedPatchEdgeSweeps r hr w a b c d
  change S.boundarySweep (0, z) = r (bilinearSquarePatch a b c d (z.val 0, z.val 1))
  obtain ⟨i, hi⟩ := z.property
  fin_cases i
  · change z.val 0 = 0 ∨ z.val 0 = 1 at hi
    rcases hi with h0 | h1
    · rw [S.boundarySweep_apply_left (0, z) h0, h0, bilinearSquarePatch_left]
      change retractedEdgeSweep r hr w a b (0, z.val 1) = _
      rw [retractedEdgeSweep_zero r hr w a b hw, retractedEdgePath_apply r hr]
      intro t
      rw [← bilinearSquarePatch_left a b c d t]
      exact h (0, t)
    · rw [S.boundarySweep_apply_right (0, z) h1, h1, bilinearSquarePatch_right]
      change retractedEdgeSweep r hr w c d (0, z.val 1) = _
      rw [retractedEdgeSweep_zero r hr w c d hw, retractedEdgePath_apply r hr]
      intro t
      rw [← bilinearSquarePatch_right a b c d t]
      exact h (1, t)
  · change z.val 1 = 0 ∨ z.val 1 = 1 at hi
    rcases hi with h0 | h1
    · rw [S.boundarySweep_apply_bottom (0, z) h0, h0, bilinearSquarePatch_bottom]
      change retractedEdgeSweep r hr w a c (0, z.val 0) = _
      rw [retractedEdgeSweep_zero r hr w a c hw, retractedEdgePath_apply r hr]
      intro t
      rw [← bilinearSquarePatch_bottom a b c d t]
      exact h (t, 0)
    · rw [S.boundarySweep_apply_top (0, z) h1, h1, bilinearSquarePatch_top]
      change retractedEdgeSweep r hr w b d (0, z.val 0) = _
      rw [retractedEdgeSweep_zero r hr w b d hw, retractedEdgePath_apply r hr]
      intro t
      rw [← bilinearSquarePatch_top a b c d t]
      exact h (t, 1)

private theorem retractedPatchBoundary_one {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b c d : E) (z : SquareBoundary) :
    (retractedPatchEdgeSweeps r hr w a b c d).boundarySweep (1, z) = r w := by
  let S := retractedPatchEdgeSweeps r hr w a b c d
  change S.boundarySweep (1, z) = r w
  obtain ⟨i, hi⟩ := z.property
  fin_cases i
  · change z.val 0 = 0 ∨ z.val 0 = 1 at hi
    rcases hi with h0 | h1
    · rw [S.boundarySweep_apply_left (1, z) h0]
      exact retractedEdgeSweep_one r hr w a b _
    · rw [S.boundarySweep_apply_right (1, z) h1]
      exact retractedEdgeSweep_one r hr w c d _
  · change z.val 1 = 0 ∨ z.val 1 = 1 at hi
    rcases hi with h0 | h1
    · rw [S.boundarySweep_apply_bottom (1, z) h0]
      exact retractedEdgeSweep_one r hr w a c _
    · rw [S.boundarySweep_apply_top (1, z) h1]
      exact retractedEdgeSweep_one r hr w b d _

/-- The loop defined by contracting the edge tracks of an admissible
retracted bilinear patch. -/
def retractedPatchLoop {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w a b c d : E} (hw : w ∈ U) (h : BilinearPatchAdmissible U a b c d) :
    GenLoop (Fin 2) M (r w) :=
  squareBoundaryContractionLoop (retractedBilinearPatch r hr h) (retractedPatchEdgeSweeps r hr w a b c d).boundarySweep
    (retractedPatchBoundary_zero r hr hw h) (retractedPatchBoundary_one r hr w a b c d)

/-- Pad a patch and contract its edges to the common basepoint. -/
def retractedPatchHomotopy {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w a b c d : E} (hw : w ∈ U) (h : BilinearPatchAdmissible U a b c d) :
    (retractedBilinearPatch r hr h).Homotopy (retractedPatchLoop r hr hw h).val :=
  (paddedSquareHomotopy (retractedBilinearPatch r hr h)).trans
    (squareBoundaryContractionHomotopy (retractedBilinearPatch r hr h)
      (retractedPatchEdgeSweeps r hr w a b c d).boundarySweep
      (retractedPatchBoundary_zero r hr hw h) (retractedPatchBoundary_one r hr w a b c d))

/-- The four oriented sides of a normalized square. -/
inductive PatchSide
  | left | right | bottom | top

/-- Parameterize a side in increasing coordinate order. -/
def PatchSide.point (side : PatchSide) (u : I) : Square :=
  match side with
  | .left => ![0, u]
  | .right => ![1, u]
  | .bottom => ![u, 0]
  | .top => ![u, 1]

theorem PatchSide.point_mem_boundary (side : PatchSide) (u : I) :
    side.point u ∈ Cube.boundary (Fin 2) := by
  cases side
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl⟩

/-- The ordered endpoint data for one side of a bilinear patch. -/
def PatchSide.corners (side : PatchSide) (a b c d : E) : E × E :=
  match side with
  | .left => (a, b)
  | .right => (c, d)
  | .bottom => (a, c)
  | .top => (b, d)

private def paddedSideParameter (t u : I) : I := squarePad t ![u, u] 0

private theorem squarePad_point (side : PatchSide) (t u : I) :
    squarePad t (side.point u) = side.point (paddedSideParameter t u) := by
  cases side <;> funext i <;> fin_cases i
  · exact squarePad_apply_eq_zero t (z := ![0, u]) (i := 0) rfl
  · rfl
  · exact squarePad_apply_eq_one t (z := ![1, u]) (i := 0) rfl
  · rfl
  · rfl
  · exact squarePad_apply_eq_zero t (z := ![u, 0]) (i := 1) rfl
  · rfl
  · exact squarePad_apply_eq_one t (z := ![u, 1]) (i := 1) rfl

private theorem bilinearSquarePatch_point (side : PatchSide) (a b c d : E) (u : I) :
    bilinearSquarePatch a b c d (side.point u 0, side.point u 1) =
      edgeLine (side.corners a b c d).1 (side.corners a b c d).2 u := by
  cases side
  · exact bilinearSquarePatch_left a b c d u
  · exact bilinearSquarePatch_right a b c d u
  · exact bilinearSquarePatch_bottom a b c d u
  · exact bilinearSquarePatch_top a b c d u

/-- The side restriction depends only on the consecutive endpoint
values of that edge. -/
def retractedPatchSideSweep {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (w a b : E) (t u : I) : M :=
  if h : t.val ≤ 1 / 2 then
    retractedEdgePath r hr a b (paddedSideParameter
      ⟨2 * t.val, (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨t.property.1, h⟩⟩ u)
  else
    retractedEdgeSweep r hr w a b
      (⟨2 * t.val - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨(lt_of_not_ge h).le, t.property.2⟩⟩,
        paddedSideParameter 1 u)

set_option maxHeartbeats 3500000 in
/-- The restrictions of the patch homotopy to its sides are given
by the common edge sweeps. -/
theorem retractedPatchHomotopy_apply_side {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w a b c d : E} (hw : w ∈ U) (h : BilinearPatchAdmissible U a b c d)
    (side : PatchSide) (t u : I) :
    retractedPatchHomotopy r hr hw h (t, side.point u) =
      retractedPatchSideSweep r hr w (side.corners a b c d).1 (side.corners a b c d).2 t u := by
  let f := retractedBilinearPatch r hr h
  let B := (retractedPatchEdgeSweeps r hr w a b c d).boundarySweep
  let H := squareBoundaryContractionHomotopy f B (retractedPatchBoundary_zero r hr hw h)
    (retractedPatchBoundary_one r hr w a b c d)
  change ((paddedSquareHomotopy f).trans H) (t, side.point u) = _
  rw [ContinuousMap.Homotopy.trans_apply (paddedSquareHomotopy f) H, retractedPatchSideSweep]
  split_ifs with ht
  · change r (bilinearSquarePatch a b c d
      (squarePad _ (side.point u) 0, squarePad _ (side.point u) 1)) = _
    rw [squarePad_point, bilinearSquarePatch_point, retractedEdgePath_apply r hr]
    intro z
    rw [← bilinearSquarePatch_point side a b c d]
    exact h _
  · change squareBoundarySweep _ _ (_, side.point u) = _
    rw [squareBoundarySweep_apply_boundary _ _ _ (side.point_mem_boundary u)]
    cases side <;> simp only [PatchSide.corners]
    · apply CompatibleSquareEdgeSweeps.boundarySweep_apply_left
      exact congrFun (squarePad_point .left 1 u) 0
    · apply CompatibleSquareEdgeSweeps.boundarySweep_apply_right
      exact congrFun (squarePad_point .right 1 u) 0
    · apply CompatibleSquareEdgeSweeps.boundarySweep_apply_bottom
      exact congrFun (squarePad_point .bottom 1 u) 1
    · apply CompatibleSquareEdgeSweeps.boundarySweep_apply_top
      exact congrFun (squarePad_point .top 1 u) 1

theorem retractedPatchSideSweep_apply_base {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) (t u : I) :
    retractedPatchSideSweep r hr w w w t u = r w := by
  unfold retractedPatchSideSweep
  split_ifs
  · rw [retractedEdgePath_apply r hr (fun z => (edgeLine_self w z).symm ▸ hw), edgeLine_self]
  · simp [retractedEdgeSweep]


end

end Uniruledness.AbelianCover
