import Uniruledness.AbelianCover.CurveWeilClassDegree
import Uniruledness.AbelianCover.ToricNefPullbackCartier

/-!
# Degrees of nef toric line bundles on arbitrary proper integral curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
variable (g : Y ⟶ toricScheme K)
variable (f : Y ⟶ Spec (CommRingCat.of K)) [IsProper f]
variable (hDim : ∀ y : Y, coheight y ≤ 1)
variable (b : ToricLineBundle K)
variable (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

private abbrev N := (Scheme.Modules.pullback g).obj b.toModule

/-- The intrinsic Weil class of a section divisor of a nef line
pulled back to an integral curve. -/
def toricNefCurvePullbackClass : WeilDivisorClassGroup (X := Y) :=
  let s := (ToricLineBundle.hasNonzeroSection_pullback K b g hb).choose
  let hs := (ToricLineBundle.hasNonzeroSection_pullback K b g hb).choose_spec
  (toricPullbackSectionCartier K g b hb s hs).toWeilClass

/-- Every choice of nonzero section represents the same class. -/
theorem toricNefCurvePullbackClass_eq (s : Γ(N K g b,⊤)) (hs : s ≠ 0) :
    toricNefCurvePullbackClass K g b hb = (toricPullbackSectionCartier K g b hb s hs).toWeilClass :=
  toricPullbackSectionCartier_toWeilClass_eq K g b hb _ s _ hs

/-- The ordinary algebraic degree of a nef line on any proper integral
curve mapping to the toric scheme. -/
def toricNefCurvePullbackDegree : ℤ :=
  curveWeilClassDegree K f hDim (toricNefCurvePullbackClass K g b hb)

/-- The degree can be computed with any nonzero global section of the
pullback, even on singular curves. -/
theorem toricNefCurvePullbackDegree_eq (s : Γ(N K g b,⊤)) (hs : s ≠ 0) :
    toricNefCurvePullbackDegree K g f hDim b hb =
      AlgebraicCycle.degree f (toricPullbackSectionCartier K g b hb s hs).toCycle := by
  rw [toricNefCurvePullbackDegree, toricNefCurvePullbackClass_eq K g b hb s hs,
    curveWeilClassDegree_cartier]

/-- Every proper integral curve has nonnegative degree against every
nef toric line bundle. -/
theorem toricNefCurvePullbackDegree_nonneg :
    0 ≤ toricNefCurvePullbackDegree K g f hDim b hb := by
  obtain ⟨s,hs,hE,hdeg⟩ := toricNefPullback_exists_effectiveCartier K g b hb f
  rw [toricNefCurvePullbackDegree_eq K g f hDim b hb s hs]
  exact hdeg

/-- The three integral numerical coordinates of a curve are the
ordinary degrees against P, Q and H. -/
def toricIntegralCurveDegreeVector (hCurveDim : ∀ y : Y, coheight y ≤ 1) : Fin 3 → ℤ :=
  fun k => toricNefCurvePullbackDegree K g f hCurveDim (toricNefBasisAlgebraicLine K k)
    (toricNefBasisAlgebraicLine_nonnegative K k)

/-- Each of the three numerical curve coordinates is nonnegative. -/
theorem toricIntegralCurveDegreeVector_nonneg (hCurveDim : ∀ y : Y, coheight y ≤ 1) (k : Fin 3) :
    0 ≤ toricIntegralCurveDegreeVector K g f hCurveDim k :=
  toricNefCurvePullbackDegree_nonneg K g f hCurveDim _
    (toricNefBasisAlgebraicLine_nonnegative K k)

end

end Uniruledness.AbelianCover
