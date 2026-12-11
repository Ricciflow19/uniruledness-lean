import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

/-!
# Path relations used in product neighborhoods of a fiber
-/

namespace Uniruledness.AbelianCover

open Path.Homotopic Path.Homotopic.Quotient

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem productPath_map_trans {Z : Type*} [TopologicalSpace Z] {a b c : X}
    (f : C(X, Z)) (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p, q using Path.Homotopic.Quotient.ind₂
  simp only [← mk_trans, ← mk_map, Path.map_trans]

theorem productPath_map_symm {Z : Type*} [TopologicalSpace Z] {a b : X}
    (f : C(X, Z)) (p : Path.Homotopic.Quotient a b) :
    p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind
  simp only [← mk_symm, ← mk_map, ← Path.map_symm]

theorem pathQuotient_symm_of_trans {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  have hCancel : (q.symm.trans p.symm).trans (p.trans q) = refl c := by
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc p.symm p q,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.symm_trans]
  calc
    _ = ((q.symm.trans p.symm).trans (p.trans q)).trans (p.trans q).symm := by
      rw [hCancel, Path.Homotopic.Quotient.refl_trans]
    _ = _ := by rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]

private theorem productPath_eq_of_projections {a b : X × Y}
    {p q : Path.Homotopic.Quotient a b} (hX : projLeft p = projLeft q) (hY : projRight p = projRight q) : p = q := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨x', y'⟩
  rw [← prod_projLeft_projRight p, ← prod_projLeft_projRight q, hX, hY]

/-- The product of two paths is represented by following the first
coordinate and then the second. -/
theorem productPath_eq_horizontal_trans_vertical {x x' : X} {y y' : Y}
    (p : Path.Homotopic.Quotient x x') (q : Path.Homotopic.Quotient y y') :
    prod p q = (prod p (refl y)).trans (prod (refl x') q) := by
  symm
  rw [comp_prod_eq_prod_comp]
  simp

/-- Two paths over the same projected path differ by a loop in the
initial fiber. -/
theorem productPath_difference_in_initial_fiber {x x' : X} {y y' : Y}
    (p q : Path.Homotopic.Quotient (x, y) (x', y')) (h : projLeft p = projLeft q) :
    p.trans q.symm = prod (refl x) ((projRight p).trans (projRight q).symm) := by
  apply productPath_eq_of_projections
  · rw [projLeft_prod]
    have hp : projLeft (p.trans q.symm) = (projLeft p).trans (projLeft q).symm := by
      simp only [projLeft, productPath_map_trans, productPath_map_symm]
    rw [hp]
    rw [h, Path.Homotopic.Quotient.trans_symm]
  · rw [projRight_prod]
    simp only [projRight, productPath_map_trans, productPath_map_symm]

/-- Conjugation by a path transports loops from the terminal fiber to
the initial fiber. Its action on the loop is the transport in the
second coordinate of the product. -/
theorem productPath_conjugate_terminal_fiber_loop {x x' : X} {y y' : Y}
    (p : Path.Homotopic.Quotient (x, y) (x', y')) (q : Path.Homotopic.Quotient y' y') :
    (p.trans (prod (refl x') q)).trans p.symm =
      prod (refl x) (((projRight p).trans q).trans (projRight p).symm) := by
  apply productPath_eq_of_projections
  · rw [projLeft_prod]
    have hp : projLeft ((p.trans (prod (refl x') q)).trans p.symm) =
        ((projLeft p).trans (projLeft (prod (refl x') q))).trans (projLeft p).symm := by
      simp only [projLeft, productPath_map_trans, productPath_map_symm]
    rw [hp, projLeft_prod, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  · rw [projRight_prod]
    have hp : projRight ((p.trans (prod (refl x') q)).trans p.symm) =
        ((projRight p).trans (projRight (prod (refl x') q))).trans (projRight p).symm := by
      simp only [projRight, productPath_map_trans, productPath_map_symm]
    rw [hp, projRight_prod]

end

end Uniruledness.AbelianCover
