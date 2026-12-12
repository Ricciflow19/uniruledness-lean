import Uniruledness.AbelianCover.ToricBranchTransverseLineLoop

/-!
# Rectangles separating the four points on the transverse line
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

abbrev toricBranchLinePunctured := {z : ℂ // ∀ b : Fin 4, z ≠ -toricBranchLineOffsets b}

/-- The ordinary map of the affine punctured line into the global
branch complement. -/
def toricBranchLinePuncturedMap : C(toricBranchLinePunctured, toricComplexBranchComplement) where
  toFun z := ⟨toricComplexVertexMap 2 ![0, 1, z.val], by
    apply (toricComplexBranchComplement_iff_avoids_divisors _).mpr
    intro b hb
    exact z.property b ((toricBranchLine_affine_mem_divisor_iff b z.val).mp hb)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (toricComplexVertexMap_openEmbedding 2).continuous.comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp [continuous_subtype_val, continuous_const]

set_option backward.isDefEq.respectTransparency false in
/-- On the exterior of the branch points, the affine map agrees with
the contraction in the chart at infinity. -/
theorem toricBranchLinePuncturedMap_exterior_loop_nullHomotopic {x : toricBranchLinePunctured}
    (p : Path x x) (hp : ∀ t, 5 < ‖(p t).val‖) :
    (p.map toricBranchLinePuncturedMap.continuous).Homotopic (Path.refl (toricBranchLinePuncturedMap x)) := by
  have hx : 5 < ‖x.val‖ := by simpa only [p.source] using hp 0
  let x' : toricBranchLineExterior := ⟨x.val, hx⟩
  let P : Path x' x' := ⟨⟨fun t => ⟨(p t).val, hp t⟩,
    (continuous_subtype_val.comp p.continuous).subtype_mk hp⟩,
    Subtype.ext (congrArg (fun a : toricBranchLinePunctured => a.val) p.source),
    Subtype.ext (congrArg (fun a : toricBranchLinePunctured => a.val) p.target)⟩
  obtain ⟨o, q, hq, ⟨H⟩⟩ := toricBranchLine_exterior_loop_nullHomotopic P
  have hAt (t : I) : q t = toricBranchLinePuncturedMap (p t) := Subtype.ext (hq t)
  have ho : toricBranchLinePuncturedMap x = o := by simpa only [p.source, q.source] using (hAt 0).symm
  have hP : q.cast ho ho = p.map toricBranchLinePuncturedMap.continuous := by
    exact DFunLike.ext _ _ hAt
  have hQ : (Path.refl o).cast ho ho = Path.refl (toricBranchLinePuncturedMap x) := by
    cases ho
    rfl
  exact ⟨(H.pathCast ho ho).cast hP hQ⟩

/-- The vertical cuts separate the four branch points, in increasing
order of their real coordinates. -/
def toricBranchLineRectangleCuts : Fin 5 → ℝ := ![-6, -3, -(3 / 2), -(1 / 2), 6]

def toricBranchLineRectPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem toricBranchLineRectPoint_re (x y : ℝ) : (toricBranchLineRectPoint x y).re = x := by
  simp [toricBranchLineRectPoint, Complex.mul_re]

@[simp] theorem toricBranchLineRectPoint_im (x y : ℝ) : (toricBranchLineRectPoint x y).im = y := by
  simp [toricBranchLineRectPoint, Complex.mul_im]

private theorem toricBranchLineOffsets_im (b : Fin 4) : (toricBranchLineOffsets b).im = 0 := by
  fin_cases b <;> norm_num [toricBranchLineOffsets]

private theorem rectangle_horizontal_avoids (x y : ℝ) (hy : y ≠ 0) (b : Fin 4) :
    toricBranchLineRectPoint x y ≠ -toricBranchLineOffsets b := by
  intro h
  exact hy (by simpa [toricBranchLineOffsets_im] using congrArg Complex.im h)

theorem toricBranchLineRectangleCuts_ne_branch (j : Fin 5) (b : Fin 4) :
    toricBranchLineRectangleCuts j ≠ (-toricBranchLineOffsets b).re := by
  fin_cases j <;> fin_cases b <;> norm_num [toricBranchLineRectangleCuts, toricBranchLineOffsets]

set_option maxHeartbeats 6000000 in
/-- Each rectangular cell contains just the indicated branch point. -/
theorem toricBranchLineRectangle_cell_contains_branch_iff (j b : Fin 4) :
    toricBranchLineRectangleCuts j.castSucc < (-toricBranchLineOffsets b).re ∧
      (-toricBranchLineOffsets b).re < toricBranchLineRectangleCuts j.succ ↔ b = Fin.rev j := by
  fin_cases j <;> fin_cases b <;> norm_num [toricBranchLineRectangleCuts, toricBranchLineOffsets, Fin.rev]

private theorem rectangle_vertical_avoids (j : Fin 5) (y : ℝ) (b : Fin 4) :
    toricBranchLineRectPoint (toricBranchLineRectangleCuts j) y ≠ -toricBranchLineOffsets b := by
  intro h
  exact toricBranchLineRectangleCuts_ne_branch j b (by simpa using congrArg Complex.re h)

/-- Points on horizontal lines of nonzero height avoid all punctures. -/
def toricBranchLineRectangleHorizontalPoint (y : ℝ) (hy : y ≠ 0) (x : ℝ) : toricBranchLinePunctured :=
  ⟨toricBranchLineRectPoint x y, rectangle_horizontal_avoids x y hy⟩

/-- Points on a vertical cut avoid all punctures. -/
def toricBranchLineRectangleVerticalPoint (j : Fin 5) (y : ℝ) : toricBranchLinePunctured :=
  ⟨toricBranchLineRectPoint (toricBranchLineRectangleCuts j) y, rectangle_vertical_avoids j y⟩

/-- A horizontal edge parameterized from its first endpoint to its second. -/
def toricBranchLineRectangleHorizontal (y : ℝ) (hy : y ≠ 0) (x x' : ℝ) :
    Path (toricBranchLineRectangleHorizontalPoint y hy x) (toricBranchLineRectangleHorizontalPoint y hy x') where
  toFun t := toricBranchLineRectangleHorizontalPoint y hy (x + (t : ℝ) * (x' - x))
  source' := Subtype.ext (by simp [toricBranchLineRectangleHorizontalPoint])
  target' := Subtype.ext (by simp [toricBranchLineRectangleHorizontalPoint])
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold toricBranchLineRectPoint
    fun_prop

/-- A vertical edge on a fixed cut. -/
def toricBranchLineRectangleVertical (j : Fin 5) (y y' : ℝ) :
    Path (toricBranchLineRectangleVerticalPoint j y) (toricBranchLineRectangleVerticalPoint j y') where
  toFun t := toricBranchLineRectangleVerticalPoint j (y + (t : ℝ) * (y' - y))
  source' := Subtype.ext (by simp [toricBranchLineRectangleVerticalPoint])
  target' := Subtype.ext (by simp [toricBranchLineRectangleVerticalPoint])
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold toricBranchLineRectPoint
    fun_prop

theorem toricBranchLineRectangleHorizontal_exterior (y x : ℝ) (hy : 5 < |y|) :
    5 < ‖toricBranchLineRectPoint x y‖ := by
  apply hy.trans_le
  simpa only [toricBranchLineRectPoint_im, Real.norm_eq_abs] using
    (Complex.abs_im_le_norm (toricBranchLineRectPoint x y))

theorem toricBranchLineRectangleVertical_exterior (x y : ℝ) (hx : 5 < |x|) :
    5 < ‖toricBranchLineRectPoint x y‖ := by
  apply hx.trans_le
  simpa only [toricBranchLineRectPoint_re, Real.norm_eq_abs] using
    (Complex.abs_re_le_norm (toricBranchLineRectPoint x y))

end

end Uniruledness.AbelianCover
