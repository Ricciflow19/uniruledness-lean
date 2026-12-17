import Uniruledness.AbelianCover.SquareBasepointTransport

/-! A homotopy on the boundary of a square extends over a padded
square. The central face retains the original map. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

private abbrev Square := Fin 2 → I
private abbrev SquareBoundary := (Cube.boundary (Fin 2) : Set Square)

variable {M : Type*} [TopologicalSpace M]

/-- A square padded by a fixed collar on its four sides. -/
def paddedSquareMap (f : C(Square, M)) : C(Square, M) :=
  f.comp ⟨squarePad 1, continuous_squarePad.comp (continuous_const.prodMk continuous_id)⟩

/-- Reparametrize the original square into the padded square. -/
def paddedSquareHomotopy (f : C(Square, M)) : f.Homotopy (paddedSquareMap f) where
  toFun := fun z => f (squarePad z.1 z.2)
  continuous_toFun := f.continuous.comp continuous_squarePad
  map_zero_left := fun z => congrArg f (squarePad_zero z)
  map_one_left := fun _ => rfl

/-- Extend a boundary homotopy across the collar of the padded square. -/
def squareBoundarySweep
    (f : C(Square, M)) (B : C(I × SquareBoundary, M)) (z : I × Square) : M :=
  if h : squareCollarDepth z.2 ≤ 1 then
    B (⟨z.1.val * (1 - squareCollarDepth z.2), by
      have hNonneg : 0 ≤ squareCollarDepth z.2 := by
        unfold squareCollarDepth
        exact mul_nonneg (by norm_num) (le_min
          (le_min (z.2 0).property.1 (sub_nonneg.mpr (z.2 0).property.2))
          (le_min (z.2 1).property.1 (sub_nonneg.mpr (z.2 1).property.2)))
      refine ⟨mul_nonneg z.1.property.1 (sub_nonneg.mpr h), ?_⟩
      exact (mul_le_of_le_one_left (sub_nonneg.mpr h) z.1.property.2).trans (by linarith)⟩,
      ⟨squarePad 1 z.2, squarePad_one_mem_boundary_of_depth_le h⟩)
  else f (squarePad 1 z.2)

/-- The extended sweep reads the original boundary homotopy on the
outer boundary, with the same collar reparametrization. -/
theorem squareBoundarySweep_apply_boundary
    (f : C(Square, M)) (B : C(I × SquareBoundary, M)) (t : I)
    {z : Square} (hz : z ∈ Cube.boundary (Fin 2)) :
    squareBoundarySweep f B (t, z) = B (t, ⟨squarePad 1 z, squarePad_mem_boundary 1 hz⟩) := by
  have hDepth := squareCollarDepth_zero_of_boundary hz
  have h : squareCollarDepth z ≤ 1 := by rw [hDepth]; norm_num
  rw [squareBoundarySweep, dite_eq_left h]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change t.val * (1 - squareCollarDepth z) = t.val
    rw [hDepth, sub_zero, mul_one]
  · rfl

set_option maxHeartbeats 3800000 in
/-- The collar extension is continuous when the boundary homotopy
starts at the original boundary restriction. -/
theorem continuous_squareBoundarySweep
    (f : C(Square, M)) (B : C(I × SquareBoundary, M))
    (h0 : ∀ z : SquareBoundary, B (0, z) = f z.val) :
    Continuous (squareBoundarySweep f B) := by
  let S : Set (I × Square) := {z | squareCollarDepth z.2 ≤ 1}
  let T : Set (I × Square) := {z | 1 ≤ squareCollarDepth z.2}
  have hS : IsClosed S := isClosed_le (continuous_squareCollarDepth.comp continuous_snd) continuous_const
  have hT : IsClosed T := isClosed_le continuous_const (continuous_squareCollarDepth.comp continuous_snd)
  have hST : S ∪ T = univ := by
    apply eq_univ_of_forall
    intro z
    change squareCollarDepth z.2 ≤ 1 ∨ 1 ≤ squareCollarDepth z.2
    exact le_total _ _
  let R := squareBoundarySweep f B
  have hSR : ContinuousOn R S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let C (z : S) : I × SquareBoundary :=
      (⟨z.val.1.val * (1 - squareCollarDepth z.val.2), by
        have hz : squareCollarDepth z.val.2 ≤ 1 := z.property
        have hNonneg : 0 ≤ squareCollarDepth z.val.2 := by
          unfold squareCollarDepth
          exact mul_nonneg (by norm_num) (le_min
            (le_min (z.val.2 0).property.1 (sub_nonneg.mpr (z.val.2 0).property.2))
            (le_min (z.val.2 1).property.1 (sub_nonneg.mpr (z.val.2 1).property.2)))
        refine ⟨mul_nonneg z.val.1.property.1 (sub_nonneg.mpr hz), ?_⟩
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hz) z.val.1.property.2).trans (by linarith)⟩,
        ⟨squarePad 1 z.val.2, squarePad_one_mem_boundary_of_depth_le z.property⟩)
    have hTime : Continuous (fun z : S => z.val.1.val * (1 - squareCollarDepth z.val.2)) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
        (continuous_const.sub (continuous_squareCollarDepth.comp (continuous_snd.comp continuous_subtype_val)))
    have hSpace : Continuous (fun z : S => squarePad 1 z.val.2) :=
      continuous_squarePad.comp (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
    have hC : Continuous C := (hTime.subtype_mk _).prodMk (hSpace.subtype_mk _)
    apply (B.continuous.comp hC).congr
    intro z
    have hz : squareCollarDepth z.val.2 ≤ 1 := z.property
    change B (C z) = R z.val
    simp only [R, squareBoundarySweep, dite_eq_left hz, C, Function.comp_apply]
  have hTR : ContinuousOn R T := by
    have hPad : Continuous (fun z : I × Square => f (squarePad 1 z.2)) :=
      f.continuous.comp (continuous_squarePad.comp (continuous_const.prodMk continuous_snd))
    exact hPad.continuousOn.congr (fun z hz => by
      change 1 ≤ squareCollarDepth z.2 at hz
      change squareBoundarySweep f B z = f (squarePad 1 z.2)
      unfold squareBoundarySweep
      split_ifs with h
      · have he := le_antisymm h hz
        rw [show (⟨z.1.val * (1 - squareCollarDepth z.2), _⟩ : I) = 0 from
          Subtype.ext (by change z.1.val * (1 - squareCollarDepth z.2) = 0; rw [he, sub_self, mul_zero])]
        exact h0 _
      · rfl)
  exact continuousOn_univ.mp (hST ▸ hSR.union_of_isClosed hTR hS hT)

/-- After padding, the extension starts at the original padded map. -/
theorem squareBoundarySweep_apply_zero
    (f : C(Square, M)) (B : C(I × SquareBoundary, M))
    (h0 : ∀ z : SquareBoundary, B (0, z) = f z.val) (z : Square) :
    squareBoundarySweep f B (0, z) = paddedSquareMap f z := by
  unfold squareBoundarySweep
  split_ifs with h
  · rw [show (⟨(0 : I).val * (1 - squareCollarDepth z), _⟩ : I) = 0 from
      Subtype.ext (by change (0 : ℝ) * (1 - squareCollarDepth z) = 0; rw [zero_mul])]
    exact h0 _
  · rfl

/-- A contraction of the boundary to a constant produces a
representative based at that constant and a homotopy from the
original padded square. -/
def squareBoundaryContractionLoop
    (f : C(Square, M)) (B : C(I × SquareBoundary, M)) {x : M}
    (h0 : ∀ z : SquareBoundary, B (0, z) = f z.val)
    (h1 : ∀ z : SquareBoundary, B (1, z) = x) : GenLoop (Fin 2) M x :=
  ⟨⟨fun z => squareBoundarySweep f B (1, z),
    (continuous_squareBoundarySweep f B h0).comp (continuous_const.prodMk continuous_id)⟩,
    fun z hz => (squareBoundarySweep_apply_boundary f B 1 hz).trans (h1 _)⟩

/-- The padded square is homotopic to its boundary-contracted loop. -/
def squareBoundaryContractionHomotopy
    (f : C(Square, M)) (B : C(I × SquareBoundary, M)) {x : M}
    (h0 : ∀ z : SquareBoundary, B (0, z) = f z.val)
    (h1 : ∀ z : SquareBoundary, B (1, z) = x) :
    (paddedSquareMap f).Homotopy (squareBoundaryContractionLoop f B h0 h1).val where
  toFun := squareBoundarySweep f B
  continuous_toFun := continuous_squareBoundarySweep f B h0
  map_zero_left := squareBoundarySweep_apply_zero f B h0
  map_one_left := fun _ => rfl

end

end Uniruledness.AbelianCover
