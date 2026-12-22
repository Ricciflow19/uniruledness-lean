import Uniruledness.AbelianCover.PathEdgeContraction
import Uniruledness.AbelianCover.SquareBoundaryHomotopyExtension

/-! Agreeing edge contractions assemble to a boundary homotopy of a
square. Their vertex tracks are the corner compatibility conditions. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval

noncomputable section

private abbrev Square := Fin 2 → I
private abbrev SquareBoundary := (Cube.boundary (Fin 2) : Set Square)

variable {M : Type*} [TopologicalSpace M]

/-- Four homotopies on the sides of a square with agreeing corner
tracks. The first variable is the time. -/
structure CompatibleSquareEdgeSweeps where
  left : C(I × I, M)
  right : C(I × I, M)
  bottom : C(I × I, M)
  top : C(I × I, M)
  left_bottom : ∀ t, left (t, 0) = bottom (t, 0)
  left_top : ∀ t, left (t, 1) = top (t, 0)
  right_bottom : ∀ t, right (t, 0) = bottom (t, 1)
  right_top : ∀ t, right (t, 1) = top (t, 1)

namespace CompatibleSquareEdgeSweeps

private def eval (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary) : M :=
  if z.2.val 0 = 0 then A.left (z.1, z.2.val 1)
  else if z.2.val 0 = 1 then A.right (z.1, z.2.val 1)
  else if z.2.val 1 = 0 then A.bottom (z.1, z.2.val 0)
  else A.top (z.1, z.2.val 0)

private theorem eval_left (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (h : z.2.val 0 = 0) : A.eval z = A.left (z.1, z.2.val 1) := by simp [eval, h]

private theorem eval_right (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (h : z.2.val 0 = 1) : A.eval z = A.right (z.1, z.2.val 1) := by simp [eval, h]

private theorem eval_bottom (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (h : z.2.val 1 = 0) : A.eval z = A.bottom (z.1, z.2.val 0) := by
  by_cases h₀ : z.2.val 0 = 0
  · simpa [eval, h₀, h] using A.left_bottom z.1
  by_cases h₁ : z.2.val 0 = 1
  · simpa [eval, h₀, h₁, h] using A.right_bottom z.1
  · simp [eval, h₀, h₁, h]

private theorem eval_top (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (h : z.2.val 1 = 1) : A.eval z = A.top (z.1, z.2.val 0) := by
  by_cases h₀ : z.2.val 0 = 0
  · simpa [eval, h₀, h] using A.left_top z.1
  by_cases h₁ : z.2.val 0 = 1
  · simpa [eval, h₀, h₁, h] using A.right_top z.1
  · simp [eval, h₀, h₁, h]

set_option maxHeartbeats 3000000 in
/-- The four side homotopies glue continuously on the boundary. -/
def boundarySweep (A : CompatibleSquareEdgeSweeps (M := M)) : C(I × SquareBoundary, M) := by
  let L : Set (I × SquareBoundary) := {z | z.2.val 0 = 0}
  let R : Set (I × SquareBoundary) := {z | z.2.val 0 = 1}
  let B : Set (I × SquareBoundary) := {z | z.2.val 1 = 0}
  let T : Set (I × SquareBoundary) := {z | z.2.val 1 = 1}
  have hcover : L ∪ R ∪ B ∪ T = univ := by
    apply eq_univ_of_forall
    rintro ⟨t, z⟩
    obtain ⟨j, hj⟩ := z.property
    change ((z.val 0 = 0 ∨ z.val 0 = 1) ∨ z.val 1 = 0) ∨ z.val 1 = 1
    fin_cases j
    · exact Or.inl (Or.inl hj)
    · exact hj.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have hEval (i : Fin 2) : Continuous (fun z : I × SquareBoundary => z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hL : IsClosed L := isClosed_eq (hEval 0) continuous_const
  have hR : IsClosed R := isClosed_eq (hEval 0) continuous_const
  have hB : IsClosed B := isClosed_eq (hEval 1) continuous_const
  have hT : IsClosed T := isClosed_eq (hEval 1) continuous_const
  have h0 : ContinuousOn A.eval L := (A.left.continuous.comp
    (continuous_fst.prodMk ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
      fun z hz => A.eval_left z hz
  have h1 : ContinuousOn A.eval R := (A.right.continuous.comp
    (continuous_fst.prodMk ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
      fun z hz => A.eval_right z hz
  have h2 : ContinuousOn A.eval B := (A.bottom.continuous.comp
    (continuous_fst.prodMk ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
      fun z hz => A.eval_bottom z hz
  have h3 : ContinuousOn A.eval T := (A.top.continuous.comp
    (continuous_fst.prodMk ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
      fun z hz => A.eval_top z hz
  exact ⟨A.eval, continuousOn_univ.mp (hcover ▸
    ((h0.union_of_isClosed h1 hL hR).union_of_isClosed h2 (hL.union hR) hB).union_of_isClosed h3
      ((hL.union hR).union hB) hT)⟩

theorem boundarySweep_apply_left (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (hz : z.2.val 0 = 0) : A.boundarySweep z = A.left (z.1, z.2.val 1) := A.eval_left z hz

theorem boundarySweep_apply_right (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (hz : z.2.val 0 = 1) : A.boundarySweep z = A.right (z.1, z.2.val 1) := A.eval_right z hz

theorem boundarySweep_apply_bottom (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (hz : z.2.val 1 = 0) : A.boundarySweep z = A.bottom (z.1, z.2.val 0) := A.eval_bottom z hz

theorem boundarySweep_apply_top (A : CompatibleSquareEdgeSweeps (M := M)) (z : I × SquareBoundary)
    (hz : z.2.val 1 = 1) : A.boundarySweep z = A.top (z.1, z.2.val 0) := A.eval_top z hz

end CompatibleSquareEdgeSweeps

end

end Uniruledness.AbelianCover
