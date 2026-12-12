import Uniruledness.AbelianCover.DenseChartFundamentalGroup
import Uniruledness.AbelianCover.GridStripBoundaryRelations
import Uniruledness.AbelianCover.ToricBranchLineRectangle
import Uniruledness.AbelianCover.ToricBranchLineRectangleWinding

/-!
# The relation from the outer boundary of the four branch rectangles
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

private abbrev X := toricBranchLinePunctured
private abbrev Y := toricComplexBranchComplement
private abbrev f := toricBranchLinePuncturedMap

private def stripCutIndex (j : ℕ) : Fin 5 := ⟨min j 4, by omega⟩

private def stripAbscissa (j : ℕ) : ℝ := toricBranchLineRectangleCuts (stripCutIndex j)

private theorem stripAbscissa_zero : stripAbscissa 0 = -6 := by
  norm_num [stripAbscissa, stripCutIndex, toricBranchLineRectangleCuts]

private theorem stripAbscissa_four : stripAbscissa 4 = 6 := by
  norm_num [stripAbscissa, stripCutIndex, toricBranchLineRectangleCuts]

private theorem stripAbscissa_bounds (j : ℕ) : -6 ≤ stripAbscissa j ∧ stripAbscissa j ≤ 6 := by
  have hAll (i : Fin 5) : -6 ≤ toricBranchLineRectangleCuts i ∧ toricBranchLineRectangleCuts i ≤ 6 := by
    fin_cases i <;> norm_num [toricBranchLineRectangleCuts]
  exact hAll (stripCutIndex j)

private def stripSubdivision (j : ℕ) : I := ⟨(stripAbscissa j + 6) / 12, by
  obtain ⟨hL, hR⟩ := stripAbscissa_bounds j
  exact ⟨by linarith, by linarith⟩⟩

private theorem lowerHeight_ne_zero : (-6 : ℝ) ≠ 0 := by norm_num
private theorem upperHeight_ne_zero : (6 : ℝ) ≠ 0 := by norm_num

private def stripPoint (y : ℝ) (hy : y ≠ 0) (j : ℕ) : X :=
  toricBranchLineRectangleHorizontalPoint y hy (stripAbscissa j)

private def stripHorizontal (y : ℝ) (hy : y ≠ 0) (i j : ℕ) : Path (stripPoint y hy i) (stripPoint y hy j) :=
  toricBranchLineRectangleHorizontal y hy (stripAbscissa i) (stripAbscissa j)

private def stripVertical (j : ℕ) : Path (stripPoint (-6) lowerHeight_ne_zero j) (stripPoint 6 upperHeight_ne_zero j) :=
  toricBranchLineRectangleVertical (stripCutIndex j) (-6) 6

private def stripBoundaryPath : Path (stripPoint (-6) lowerHeight_ne_zero 0) (stripPoint (-6) lowerHeight_ne_zero 0) :=
  (((stripHorizontal (-6) lowerHeight_ne_zero 0 4).trans (stripVertical 4)).trans
    (stripHorizontal 6 upperHeight_ne_zero 0 4).symm).trans (stripVertical 0).symm

private theorem path_trans_stays {Z : Type*} [TopologicalSpace Z] {a b c : Z} (p : Path a b) (q : Path b c)
    (P : Z → Prop) (hp : ∀ s, P (p s)) (hq : ∀ s, P (q s)) (s : I) : P ((p.trans q) s) := by
  rw [Path.trans_apply]
  split_ifs <;> first | exact hp _ | exact hq _

set_option backward.isDefEq.respectTransparency false in
private theorem stripBoundaryPath_exterior (s : I) : 5 < ‖(stripBoundaryPath s).val‖ := by
  have hBottom (t : I) : 5 < ‖(stripHorizontal (-6) lowerHeight_ne_zero 0 4 t).val‖ :=
    toricBranchLineRectangleHorizontal_exterior _ _ (by norm_num)
  have hTop (t : I) : 5 < ‖((stripHorizontal 6 upperHeight_ne_zero 0 4).symm t).val‖ :=
    toricBranchLineRectangleHorizontal_exterior _ _ (by norm_num)
  have hRight (t : I) : 5 < ‖(stripVertical 4 t).val‖ := by
    apply toricBranchLineRectangleVertical_exterior
    change 5 < |stripAbscissa 4|
    rw [stripAbscissa_four]
    norm_num
  have hLeft (t : I) : 5 < ‖((stripVertical 0).symm t).val‖ := by
    apply toricBranchLineRectangleVertical_exterior
    change 5 < |stripAbscissa 0|
    rw [stripAbscissa_zero]
    norm_num
  let P (z : X) := 5 < ‖z.val‖
  let bottom := stripHorizontal (-6) lowerHeight_ne_zero 0 4
  let right := stripVertical 4
  let top := (stripHorizontal 6 upperHeight_ne_zero 0 4).symm
  let left := (stripVertical 0).symm
  have hBR := path_trans_stays bottom right P hBottom hRight
  have hBRT := path_trans_stays (bottom.trans right) top P hBR hTop
  exact path_trans_stays ((bottom.trans right).trans top) left P hBRT hLeft s

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem stripHorizontal_path_label_product {G : Type*} [Group G] {o : Y}
    (χ : FundamentalGroup Y o →* G) (r : ∀ x : Y, Path.Homotopic.Quotient o x) (y : ℝ) (hy : y ≠ 0)
    (n : ℕ) :
    gridPathProduct (fun j => fundamentalGroupPathLabel χ r (mk ((stripHorizontal y hy j (j + 1)).map f.continuous))) n =
      fundamentalGroupPathLabel χ r (mk ((stripHorizontal y hy 0 n).map f.continuous)) := by
  let p := (stripHorizontal y hy 0 4).map f.continuous
  let v (j : ℕ) := f (stripPoint y hy j)
  have hv (j : ℕ) : v j = p (stripSubdivision j) := by
    apply congrArg f
    apply Subtype.ext
    change toricBranchLineRectPoint (stripAbscissa j) y =
      toricBranchLineRectPoint (stripAbscissa 0 + (stripSubdivision j : ℝ) *
        (stripAbscissa 4 - stripAbscissa 0)) y
    congr 1
    simp only [stripSubdivision, stripAbscissa_zero, stripAbscissa_four]
    ring
  let e (j : ℕ) : Path (v j) (v (j + 1)) := (stripHorizontal y hy j (j + 1)).map f.continuous
  have he (j : ℕ) (t : I) : e j t = p (Icc.convexComb (stripSubdivision j) (stripSubdivision (j + 1)) t) := by
    apply congrArg f
    apply Subtype.ext
    change toricBranchLineRectPoint (stripAbscissa j + (t : ℝ) * (stripAbscissa (j + 1) - stripAbscissa j)) y =
      toricBranchLineRectPoint (stripAbscissa 0 +
        (Icc.convexComb (stripSubdivision j) (stripSubdivision (j + 1)) t : ℝ) *
          (stripAbscissa 4 - stripAbscissa 0)) y
    congr 1
    simp only [Icc.coe_convexComb, stripSubdivision, stripAbscissa_zero, stripAbscissa_four]
    ring
  have h := gridPathProduct_eq_subpath_label χ r p stripSubdivision v hv e he n
  change gridPathProduct (fun j => fundamentalGroupPathLabel χ r (mk (e j))) n = _
  rw [h]
  congr 2
  apply DFunLike.ext
  intro s
  apply congrArg f
  apply Subtype.ext
  change toricBranchLineRectPoint (stripAbscissa 0 +
      (Icc.convexComb (stripSubdivision 0) (stripSubdivision n) s : ℝ) *
        (stripAbscissa 4 - stripAbscissa 0)) y =
    toricBranchLineRectPoint (stripAbscissa 0 + (s : ℝ) * (stripAbscissa n - stripAbscissa 0)) y
  congr 1
  simp only [Icc.coe_convexComb, stripSubdivision, stripAbscissa_zero, stripAbscissa_four]
  ring

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The four rectangular boundaries, transported along the bottom
edges, have trivial ordered product in the global branch complement. -/
theorem toricBranchLine_rectangle_strip_boundary_relation {G : Type*} [Group G] {o : Y}
    (χ : FundamentalGroup Y o →* G) (r : ∀ x : Y, Path.Homotopic.Quotient o x) :
    let bottom (j : ℕ) := fundamentalGroupPathLabel χ r
      (mk ((stripHorizontal (-6) lowerHeight_ne_zero j (j + 1)).map f.continuous))
    let top (j : ℕ) := fundamentalGroupPathLabel χ r
      (mk ((stripHorizontal 6 upperHeight_ne_zero j (j + 1)).map f.continuous))
    let vertical (j : ℕ) := fundamentalGroupPathLabel χ r (mk ((stripVertical j).map f.continuous))
    gridPathProduct (fun j => MulOpposite.op (gridPathProduct bottom j *
      gridStripCellBoundary bottom top vertical j * (gridPathProduct bottom j)⁻¹)) 4 = 1 := by
  intro bottom top vertical
  let label {a b : X} (p : Path a b) := fundamentalGroupPathLabel χ r (mk (p.map f.continuous))
  have hNull := toricBranchLinePuncturedMap_exterior_loop_nullHomotopic stripBoundaryPath stripBoundaryPath_exterior
  have hLoop : label stripBoundaryPath = 1 := by
    change fundamentalGroupPathLabel χ r (mk (stripBoundaryPath.map f.continuous)) = 1
    rw [Path.Homotopic.Quotient.eq.mpr hNull, mk_refl, fundamentalGroupPathLabel_refl]
  have hTrans {a b c : X} (p : Path a b) (q : Path b c) : label (p.trans q) = label p * label q := by
    simp only [label, Path.map_trans, mk_trans, fundamentalGroupPathLabel_trans]
  have hInv {a b : X} (p : Path a b) : label p.symm = (label p)⁻¹ := by
    simp only [label, ← Path.map_symm, mk_symm, fundamentalGroupPathLabel_symm]
  have hOuter : gridStripOuterBoundary bottom top vertical 4 = 1 := by
    unfold gridStripOuterBoundary
    rw [stripHorizontal_path_label_product χ r (-6) lowerHeight_ne_zero 4,
      stripHorizontal_path_label_product χ r 6 upperHeight_ne_zero 4]
    simpa only [stripBoundaryPath, hTrans, hInv, label] using hLoop
  have h := gridStripOuterBoundary_eq_transported_cell_product bottom top vertical 4
  rw [hOuter, MulOpposite.op_one] at h
  exact h.symm

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The boundary relation applies to the same based meridians used to
compute the winding and the monodromy of the four punctures. -/
theorem toricBranchLine_based_meridian_product_relation {G : Type*} [Group G] {o : Y}
    (χ : FundamentalGroup Y o →* G) (r : ∀ x : Y, Path.Homotopic.Quotient o x) :
    let l (j : Fin 4) := MulOpposite.op (fundamentalGroupPathLabel χ r
      (mk ((toricBranchLineMeridian j).map f.continuous)))
    l 0 * l 1 * l 2 * l 3 = 1 := by
  let label {a b : X} (p : Path a b) := fundamentalGroupPathLabel χ r (mk (p.map f.continuous))
  let bottom (j : ℕ) := label (stripHorizontal (-6) lowerHeight_ne_zero j (j + 1))
  let top (j : ℕ) := label (stripHorizontal 6 upperHeight_ne_zero j (j + 1))
  let vertical (j : ℕ) := label (stripVertical j)
  let term (j : ℕ) := MulOpposite.op (gridPathProduct bottom j *
    gridStripCellBoundary bottom top vertical j * (gridPathProduct bottom j)⁻¹)
  have hOld : gridPathProduct term 4 = 1 := toricBranchLine_rectangle_strip_boundary_relation χ r
  have hTrans {a b c : X} (p : Path a b) (q : Path b c) : label (p.trans q) = label p * label q := by
    simp only [label, Path.map_trans, mk_trans, fundamentalGroupPathLabel_trans]
  have hInv {a b : X} (p : Path a b) : label p.symm = (label p)⁻¹ := by
    simp only [label, ← Path.map_symm, mk_symm, fundamentalGroupPathLabel_symm]
  have hTerm (j : Fin 4) : term j.val = MulOpposite.op (label (toricBranchLineMeridian j)) := by
    have hBottom : gridPathProduct bottom j.val = label
        (stripHorizontal (-6) lowerHeight_ne_zero 0 j.val) :=
      stripHorizontal_path_label_product χ r (-6) lowerHeight_ne_zero j.val
    change MulOpposite.op (gridPathProduct bottom j.val * gridStripCellBoundary bottom top vertical j.val *
      (gridPathProduct bottom j.val)⁻¹) = _
    rw [hBottom]
    simp only [toricBranchLineMeridian, toricBranchLineRectangleCellLoop, toricBranchLineRectangleCellTop,
      toricBranchLineRectangleCellLeft, hTrans, hInv, gridStripCellBoundary]
    fin_cases j <;> rfl
  have hProduct : term 0 * term 1 * term 2 * term 3 = 1 := by
    simpa only [gridPathProduct, one_mul] using hOld
  have h₀ : term 0 = MulOpposite.op (label (toricBranchLineMeridian 0)) := hTerm ⟨0, by decide⟩
  have h₁ : term 1 = MulOpposite.op (label (toricBranchLineMeridian 1)) := hTerm ⟨1, by decide⟩
  have h₂ : term 2 = MulOpposite.op (label (toricBranchLineMeridian 2)) := hTerm ⟨2, by decide⟩
  have h₃ : term 3 = MulOpposite.op (label (toricBranchLineMeridian 3)) := hTerm ⟨3, by decide⟩
  rw [h₀, h₁, h₂, h₃] at hProduct
  exact hProduct

end

end Uniruledness.AbelianCover
