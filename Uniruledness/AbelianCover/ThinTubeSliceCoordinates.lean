import Uniruledness.AbelianCover.CoordinateMetricConstantScaling
import Uniruledness.AbelianCover.DiagonalAffineScalarCurvature

/-!
# Rescaling the slice coordinates of a thin tube
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V := I ⊕ J → ℝ
private abbrev Ang := ℝ → V (I := I) (J := J) → Matrix I I ℝ
private abbrev Mix := ℝ → V (I := I) (J := J) → Matrix I J ℝ
private abbrev Tan := ℝ → V (I := I) (J := J) → Matrix J J ℝ

/-- A slice metric whose angular and mixed blocks vanish to order two
in the tube radius. -/
def thinTubeSliceMetric (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J)) (r : ℝ) (z : V (I := I) (J := J)) :
    Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks (r^2 • A r z) (r^2 • C r z) (r^2 • (C r z)ᵀ) (B r z)

private def thinTubeDilation (r : ℝ) : V (I := I) (J := J) := Sum.elim (fun _ => 1) (fun _ => r)

private def thinTubeTranslation (q : V (I := I) (J := J)) : V (I := I) (J := J) :=
  Sum.elim (fun _ => 0) (secondCoordinateProjection q)

private def thinTubeSliceCoordinates (p : ℝ × V (I := I) (J := J)) (z : V (I := I) (J := J)) :
    V (I := I) (J := J) := diagonalAffineCoordinates (thinTubeTranslation p.2) (thinTubeDilation p.1) z

/-- The tube slice with radial scaling factored out after zooming into
the tangential coordinates near the chosen anchor. This expression
extends to radius zero. -/
def thinTubeNormalizedSliceMetric (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (p : ℝ × V (I := I) (J := J)) (z : V (I := I) (J := J)) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  let y := thinTubeSliceCoordinates p z
  fromBlocks (A p.1 y) (p.1 • C p.1 y) (p.1 • (C p.1 y)ᵀ) (B p.1 y)

/-- The coordinate of the anchor in the zoomed slice chart. -/
def thinTubeNormalizedSlicePoint : V (I := I) (J := J) →L[ℝ] V (I := I) (J := J) :=
  ContinuousLinearMap.pi fun k => Sum.elim
    (fun i => ContinuousLinearMap.proj (.inl i)) (fun _ => 0) k

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem thinTubeChart_at_anchor (r : ℝ) (q : V (I := I) (J := J)) :
    diagonalAffineCoordinates (thinTubeTranslation q) (thinTubeDilation r) (thinTubeNormalizedSlicePoint q) = q := by
  funext k
  cases k <;> simp [diagonalAffineCoordinates, thinTubeTranslation, thinTubeDilation,
    thinTubeNormalizedSlicePoint, secondCoordinateProjection]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem thinTubeNormalizedSliceMetric_at_anchor (A : Ang (I := I) (J := J))
    (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J)) (r : ℝ) (z : V (I := I) (J := J)) :
    thinTubeNormalizedSliceMetric A C B (r, z) (thinTubeNormalizedSlicePoint z) =
      fromBlocks (A r z) (r • C r z) (r • (C r z)ᵀ) (B r z) := by
  simp only [thinTubeNormalizedSliceMetric, thinTubeSliceCoordinates, thinTubeChart_at_anchor]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem thinTubeNormalizedSliceMetric_eq (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J)) (r : ℝ)
    (q : V (I := I) (J := J)) (hr : r ≠ 0) :
    thinTubeNormalizedSliceMetric A C B (r, q) = fun z => (r^2)⁻¹ •
      diagonalAffineCoordinateMetric (thinTubeSliceMetric A C B r) (thinTubeTranslation q) (thinTubeDilation r) z := by
  funext z
  ext (i | i) (j | j) <;>
    simp only [thinTubeNormalizedSliceMetric, thinTubeSliceMetric, thinTubeSliceCoordinates,
      diagonalAffineCoordinateMetric, Matrix.of_apply,
      thinTubeDilation, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hr]

theorem thinTubeSliceMetric_isUnit_det_of_normalized
    (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (r : ℝ) (q : V (I := I) (J := J)) (hr : r ≠ 0)
    (hDet : IsUnit (thinTubeNormalizedSliceMetric A C B (r, q) (thinTubeNormalizedSlicePoint q)).det) :
    IsUnit (thinTubeSliceMetric A C B r q).det := by
  rw [thinTubeNormalizedSliceMetric_eq A C B r q hr] at hDet
  have hPull : IsUnit (diagonalAffineCoordinateMetric (thinTubeSliceMetric A C B r)
      (thinTubeTranslation q) (thinTubeDilation r) (thinTubeNormalizedSlicePoint q)).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hZero
    exact isUnit_iff_ne_zero.mp hDet (by rw [Matrix.det_smul, hZero, mul_zero])
  have h := diagonalAffineCoordinateMetric_isUnit_det_original _ _ _ _ hPull
  simpa only [thinTubeChart_at_anchor] using h

/-- The zoomed slice has scalar curvature equal to `r²` times the
original slice curvature at the anchor. -/
theorem thinTubeNormalizedSliceMetric_scalarCurvature (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (r : ℝ) (q : V (I := I) (J := J)) (hr : r ≠ 0)
    (hDet : IsUnit ((thinTubeSliceMetric A C B r) q).det)
    (hReg : ∀ i j, ContDiffAt ℝ 2 (fun z => thinTubeSliceMetric A C B r z i j) q) :
    let g := thinTubeSliceMetric A C B r
    let g' := thinTubeNormalizedSliceMetric A C B (r, q)
    coordinateScalarCurvature g' (coordinateChristoffel g') (thinTubeNormalizedSlicePoint q) =
      r^2 * coordinateScalarCurvature g (coordinateChristoffel g) q := by
  let g := thinTubeSliceMetric A C B r
  let b := thinTubeTranslation q
  let d := thinTubeDilation r (I := I) (J := J)
  let x := thinTubeNormalizedSlicePoint q
  have hAnchor : diagonalAffineCoordinates b d x = q := thinTubeChart_at_anchor r q
  have hD (i : I ⊕ J) : d i ≠ 0 := by cases i <;> simp [d, thinTubeDilation, hr]
  have hG : IsUnit (g (diagonalAffineCoordinates b d x)).det := hAnchor.symm ▸ hDet
  have hGReg (i j : I ⊕ J) : ContDiffAt ℝ 2 (fun z => g z i j) (diagonalAffineCoordinates b d x) :=
    hAnchor.symm ▸ hReg i j
  have hPullDet := diagonalAffineCoordinateMetric_isUnit_det g b d x hD hG
  have hPullReg := fun i j => diagonalAffineCoordinateMetric_contDiffAt g b d x 2 i j (hGReg i j)
  dsimp only
  rw [thinTubeNormalizedSliceMetric_eq A C B r q hr,
    coordinateScalarCurvature_const_smul _ _ _ (inv_ne_zero (pow_ne_zero 2 hr))
      (coordinateMatrix_eventually_nonsingular_differentiable hPullReg hPullDet),
    inv_inv, coordinateScalarCurvature_diagonalAffine g b d x hD hG hGReg, hAnchor]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- At radius zero the normalized slice splits into the angular metric
and the tangent metric frozen at the anchor. -/
theorem thinTubeNormalizedSliceMetric_zero (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    (hA : ∀ z, A 0 z = a (firstCoordinateProjection z))
    (hB : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (q : V (I := I) (J := J)) :
    thinTubeNormalizedSliceMetric A C B (0, q) = productCoordinateMetric a (fun _ => b (secondCoordinateProjection q)) := by
  funext z
  have hFirst : firstCoordinateProjection (diagonalAffineCoordinates (thinTubeTranslation q) (thinTubeDilation 0) z) =
      firstCoordinateProjection z := by
    ext i
    simp [diagonalAffineCoordinates, firstCoordinateProjection, thinTubeTranslation, thinTubeDilation]
  have hSecond : secondCoordinateProjection
      (diagonalAffineCoordinates (thinTubeTranslation q) (thinTubeDilation 0) z) = secondCoordinateProjection q := by
    ext j
    simp [diagonalAffineCoordinates, secondCoordinateProjection, thinTubeTranslation, thinTubeDilation]
  simp [thinTubeNormalizedSliceMetric, thinTubeSliceCoordinates, productCoordinateMetric, hA, hB, hFirst, hSecond]

omit [DecidableEq I] [DecidableEq J] in
theorem thinTubeSliceMetric_contDiffAt (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (n : ℕ∞ω) (p : ℝ × V (I := I) (J := J))
    (ha : ∀ i j, ContDiffAt ℝ n (fun z => A z.1 z.2 i j) p)
    (hc : ∀ i j, ContDiffAt ℝ n (fun z => C z.1 z.2 i j) p)
    (hb : ∀ i j, ContDiffAt ℝ n (fun z => B z.1 z.2 i j) p) (i j : I ⊕ J) :
    ContDiffAt ℝ n (fun z => thinTubeSliceMetric A C B z.1 z.2 i j) p := by
  have hR : ContDiffAt ℝ n (fun z : ℝ × V (I := I) (J := J) => z.1^2) p := contDiffAt_fst.pow 2
  rcases i with i | i <;> rcases j with j | j
  · exact hR.mul (ha i j)
  · exact hR.mul (hc i j)
  · exact hR.mul (hc j i)
  · exact hb i j

omit [DecidableEq I] [DecidableEq J] in
private theorem thinTubeSliceCoordinates_contDiff (n : ℕ∞ω) :
    ContDiff ℝ n (fun w : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J) =>
      (w.1.1, thinTubeSliceCoordinates w.1 w.2)) := by
  have hR : ContDiff ℝ n (fun w : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J) => w.1.1) :=
    contDiff_fst.comp contDiff_fst
  refine hR.prodMk (contDiff_pi.mpr ?_)
  intro k
  have hZ : ContDiff ℝ n (fun w : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J) => w.2 k) :=
    (contDiff_apply ℝ _ k).comp contDiff_snd
  rcases k with i | j
  · simpa [thinTubeSliceCoordinates, diagonalAffineCoordinates, thinTubeTranslation, thinTubeDilation] using hZ
  · have hBase : ContDiff ℝ n (fun w : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J) => w.1.2 (.inr j)) :=
      (contDiff_apply ℝ _ (Sum.inr j)).comp (contDiff_snd.comp contDiff_fst)
    exact hBase.add (hR.mul hZ)

/-- The rescaled family inherits the regularity of the three slice blocks. -/
theorem thinTubeNormalizedSliceMetric_contDiffAt (A : Ang (I := I) (J := J)) (C : Mix (I := I) (J := J))
    (B : Tan (I := I) (J := J)) (n : ℕ∞ω) (p : ℝ × V (I := I) (J := J)) (z : V (I := I) (J := J))
    (ha : ∀ i j, ContDiffAt ℝ n (fun w => A w.1 w.2 i j) (p.1, thinTubeSliceCoordinates p z))
    (hc : ∀ i j, ContDiffAt ℝ n (fun w => C w.1 w.2 i j) (p.1, thinTubeSliceCoordinates p z))
    (hb : ∀ i j, ContDiffAt ℝ n (fun w => B w.1 w.2 i j) (p.1, thinTubeSliceCoordinates p z))
    (i j : I ⊕ J) : ContDiffAt ℝ n (fun w => thinTubeNormalizedSliceMetric A C B w.1 w.2 i j) (p, z) := by
  let P (w : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J)) := (w.1.1, thinTubeSliceCoordinates w.1 w.2)
  have hP : ContDiffAt ℝ n P (p, z) := (thinTubeSliceCoordinates_contDiff n).contDiffAt
  have hR : ContDiffAt ℝ n (fun w : (ℝ × V (I := I) (J := J)) × V (I := I) (J := J) => w.1.1) (p, z) :=
    contDiffAt_fst.comp (p, z) contDiffAt_fst
  have hC (i : I) (j : J) : ContDiffAt ℝ n (fun w => C w.1.1 (thinTubeSliceCoordinates w.1 w.2) i j) (p, z) := by
    simpa only [Function.comp_def, P] using (hc i j).comp (p, z) hP
  rcases i with i | i <;> rcases j with j | j
  · exact (ha i j).comp (p, z) hP
  · exact hR.mul (hC i j)
  · exact hR.mul (hC j i)
  · exact (hb i j).comp (p, z) hP

/-- At the zoomed anchor, joint regularity follows from regularity of
the slice blocks at the unscaled anchor. -/
theorem thinTubeNormalizedSliceMetric_contDiffAt_anchor (A : Ang (I := I) (J := J))
    (C : Mix (I := I) (J := J)) (B : Tan (I := I) (J := J))
    (n : ℕ∞ω) (p : ℝ × V (I := I) (J := J))
    (ha : ∀ i j, ContDiffAt ℝ n (fun w => A w.1 w.2 i j) p)
    (hc : ∀ i j, ContDiffAt ℝ n (fun w => C w.1 w.2 i j) p)
    (hb : ∀ i j, ContDiffAt ℝ n (fun w => B w.1 w.2 i j) p) (i j : I ⊕ J) :
    ContDiffAt ℝ n (fun w => thinTubeNormalizedSliceMetric A C B w.1 w.2 i j) (p, thinTubeNormalizedSlicePoint p.2) := by
  have hZ : thinTubeSliceCoordinates p (thinTubeNormalizedSlicePoint p.2) = p.2 := thinTubeChart_at_anchor p.1 p.2
  exact thinTubeNormalizedSliceMetric_contDiffAt A C B n p (thinTubeNormalizedSlicePoint p.2)
    (fun i j => by simpa only [hZ] using ha i j) (fun i j => by simpa only [hZ] using hc i j)
    (fun i j => by simpa only [hZ] using hb i j) i j

end

end Uniruledness.AbelianCover
