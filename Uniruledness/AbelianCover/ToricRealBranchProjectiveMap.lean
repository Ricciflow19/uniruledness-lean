import Uniruledness.AbelianCover.ToricFixedRealManifold
import Uniruledness.AbelianCover.RealProjectiveFixedPoints
import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation
import Uniruledness.AbelianCover.NormalizationComplexAffineRadicalRatios

/-!
# The four actual branch sections as a map of real point spaces to real projective space
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev R := toricRealPoints
private abbrev P := realProjectivePoints (Fin 4)

private abbrev complexSection (i : MaximalChart) (z : U) (b : Fin 4) :=
  MvPolynomial.aeval (realToricCoordinateInclusion z) (hBranchPolynomialSection ℂ i b)

/-- The four real branch values in a real toric affine vertex chart. -/
def realToricBranchVector (i : MaximalChart) (z : U) : Fin 4 → ℝ :=
  fun b => (complexSection i z b).re

/-- Evaluation in the complex vertex chart is the complexification of its real branch values. -/
theorem realToricBranchVector_complexify (i : MaximalChart) (z : U) (b : Fin 4) :
    (realToricBranchVector i z b : ℂ) = complexSection i z b := by
  apply Complex.conj_eq_iff_re.mp
  have hZ : complexCoordinateConjugation (realToricCoordinateInclusion z) = realToricCoordinateInclusion z := by
    funext j
    simp
  exact (hBranchPolynomialSection_conjugation i (realToricCoordinateInclusion z) b).symm.trans
    (congrArg (fun w => MvPolynomial.aeval w (hBranchPolynomialSection ℂ i b)) hZ)

/-- The branch sections have no common zero on the real toric base. -/
theorem realToricBranchVector_ne_zero (i : MaximalChart) (z : U) : realToricBranchVector i z ≠ 0 := by
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i (realToricCoordinateInclusion z)
  let := C.ground
  obtain ⟨g, hg, _⟩ := (C.complexBaseDomain_iff_existsUnique (realToricCoordinateInclusion z)).mp hC
  have hd : complexSection i z (C.perm 3) ≠ 0 := by
    have h := C.eval_branchSections g (C.perm 3)
    rw [hg, C.denominator_eq] at h
    change g ↑C.denominator = complexSection i z (C.perm 3) at h
    rw [← h]
    exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map g)
  intro h
  have hAt := congrFun h (C.perm 3)
  exact hd ((realToricBranchVector_complexify i z (C.perm 3)).symm.trans (by rw [hAt]; rfl))

/-- These real branch evaluations are smooth in real toric affine coordinates. -/
theorem realToricBranchVector_contDiff (i : MaximalChart) : ContDiff ℝ ∞ (realToricBranchVector i) := by
  apply contDiff_pi.mpr
  intro b
  have hA : ∀ z : U, AnalyticAt ℝ (fun w => complexSection i w b) z := fun z =>
    ((complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i b)
      (realToricCoordinateInclusion z)).restrictScalars (𝕜 := ℝ)).comp (realToricCoordinateInclusion.analyticAt z)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact Complex.reCLM.contDiff.contDiffAt.comp z (hA z).contDiffAt

/-- The chosen projective branch values do not depend on the real vertex chart. -/
theorem realToricBranchVector_projective_compatible (i j : MaximalChart) (z w : U)
    (h : toricRealVertexMap i z = toricRealVertexMap j w) :
    realProjectivePoint (realToricBranchVector i z) (realToricBranchVector_ne_zero i z) =
      realProjectivePoint (realToricBranchVector j w) (realToricBranchVector_ne_zero j w) := by
  obtain ⟨e, _, hEq⟩ := toricComplexVertexMap_branchEquations_changeFrame i j
    (realToricCoordinateInclusion z) (realToricCoordinateInclusion w) (congrArg Subtype.val h)
  apply (realProjectivePoint_eq_iff _ _ _ _).mpr
  refine ⟨(e (toricBranchCartierOverlapUnit i j)).re, funext fun b => ?_⟩
  have hB := hEq b
  change complexSection i z b = e (toricBranchCartierOverlapUnit i j) * complexSection j w b at hB
  rw [← realToricBranchVector_complexify i z b, ← realToricBranchVector_complexify j w b] at hB
  have hR := congrArg Complex.re hB
  simpa [Complex.mul_re, smul_eq_mul] using hR.symm

private theorem branchVertex_exists (q : R) : ∃ i z, toricRealVertexMap i z = q := by
  obtain ⟨i, w, hw⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
  change toricComplexVertexMap i w = q.val at hw
  have hW : toricComplexVertexMap i w ∈ toricRealPoints := hw.symm ▸ q.property
  let z := realToricCoordinateProjection w
  have hZ : realToricCoordinateInclusion z = w :=
    funext ((toricComplexVertexMap_mem_realPoints_iff i w).mp hW)
  exact ⟨i, z, Subtype.ext ((congrArg (toricComplexVertexMap i) hZ).trans hw)⟩

/-- The actual branch map on the real toric base, defined by the four real sections of the same line bundle. -/
def toricRealBranchProjectiveMap (q : R) : P :=
  realProjectivePoint (realToricBranchVector (branchVertex_exists q).choose (branchVertex_exists q).choose_spec.choose)
    (realToricBranchVector_ne_zero _ _)

@[simp] theorem toricRealBranchProjectiveMap_vertexMap (i : MaximalChart) (z : U) :
    toricRealBranchProjectiveMap (toricRealVertexMap i z) =
      realProjectivePoint (realToricBranchVector i z) (realToricBranchVector_ne_zero i z) :=
  realToricBranchVector_projective_compatible _ _ _ _ (branchVertex_exists (toricRealVertexMap i z)).choose_spec.choose_spec

/-- The real branch map is continuous on the compact actual real base. -/
theorem toricRealBranchProjectiveMap_continuous : Continuous toricRealBranchProjectiveMap := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨i, z, rfl⟩ := branchVertex_exists q
  let E := toricRealVertexChart i
  let H (z : U) := realProjectivePoint (realToricBranchVector i z) (realToricBranchVector_ne_zero i z)
  have hH : Continuous H := continuous_realProjectivePoint _ (realToricBranchVector_contDiff i).continuous _
  have hQ : toricRealVertexMap i z ∈ E.source := E.map_target (by simp [E])
  have hCont : ContinuousAt (fun q => H (E q)) (toricRealVertexMap i z) :=
    hH.continuousAt.comp (E.continuousAt hQ)
  apply hCont.congr
  filter_upwards [E.open_source.eventually_mem hQ] with q hq
  have hEq : toricRealVertexMap i (E q) = q := E.left_inv hq
  change H (E q) = toricRealBranchProjectiveMap q
  exact (toricRealBranchProjectiveMap_vertexMap i (E q)).symm.trans (congrArg toricRealBranchProjectiveMap hEq)

end

end Uniruledness.AbelianCover
