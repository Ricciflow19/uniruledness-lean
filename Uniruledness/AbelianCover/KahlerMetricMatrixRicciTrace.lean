import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Uniruledness.AbelianCover.KahlerRicciCurvatureTrace

/-!
# The Ricci contraction for a positive Hermitian metric matrix
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ

/-- The Ricci form of a curvature matrix is the negative imaginary trace.
Here the unitary basis is computed using the given positive Hermitian
matrix at the point, and the trace uses the holomorphic coordinates. -/
theorem kahlerMetricMatrixRicciForm_eq_neg_imaginaryTrace (H : Mat) (hH : H.PosDef)
    (R : V → V → Mat)
    (hFirst : ∀ u v, R u v = -R v u)
    (hLast : ∀ u v, (R u v)ᴴ * H + H * R u v = 0)
    (hBianchi : ∀ u v w, (R u v) *ᵥ w + (R v w) *ᵥ u + (R w u) *ᵥ v = 0)
    (u v : V) :
    letI : NormedAddCommGroup V := H.toNormedAddCommGroup hH
    letI : SeminormedAddCommGroup V := H.toSeminormedAddCommGroup hH.posSemidef
    letI : InnerProductSpace ℂ V := H.toInnerProductSpace hH.posSemidef
    ∀ b : OrthonormalBasis I ℂ V,
      kahlerRealRicciContraction b (fun a c => (R a c).mulVecLin) (Complex.I • u) v =
        -(R u v).trace.im := by
  letI : NormedAddCommGroup V := H.toNormedAddCommGroup hH
  letI : SeminormedAddCommGroup V := H.toSeminormedAddCommGroup hH.posSemidef
  letI : InnerProductSpace ℂ V := H.toInnerProductSpace hH.posSemidef
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro b
  let T (a c : V) := (R a c).mulVecLin
  have hFirst' (a c d e : V) : kahlerCovariantCurvature T a c d e =
      -kahlerCovariantCurvature T c a d e := by
    unfold kahlerCovariantCurvature T
    rw [hFirst a c, Matrix.mulVecLin_apply, Matrix.neg_mulVec, inner_neg_left]
    rfl
  have hLast' (a c d e : V) : kahlerCovariantCurvature T a c d e =
      -kahlerCovariantCurvature T a c e d := by
    let M := R a c
    unfold kahlerCovariantCurvature
    change ⟪M *ᵥ d, e⟫_ℝ = -⟪M *ᵥ e, d⟫_ℝ
    rw [real_inner_comm d (M *ᵥ e)]
    apply eq_neg_of_add_eq_zero_left
    change ((H *ᵥ e) ⬝ᵥ star (M *ᵥ d)).re + ((H *ᵥ (M *ᵥ e)) ⬝ᵥ star d).re = 0
    rw [dotProduct_comm (H *ᵥ e), dotProduct_comm (H *ᵥ (M *ᵥ e)),
      ← Complex.add_re, star_mulVec M d, ← dotProduct_mulVec (star d) Mᴴ (H *ᵥ e),
      Matrix.mulVec_mulVec e Mᴴ H, Matrix.mulVec_mulVec e H M,
      ← dotProduct_add, ← Matrix.add_mulVec, show Mᴴ * H + H * M = 0 from hLast a c,
      Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  have hBianchi' (a c d e : V) :
      kahlerCovariantCurvature T a c d e + kahlerCovariantCurvature T c d a e +
        kahlerCovariantCurvature T d a c e = 0 := by
    unfold kahlerCovariantCurvature
    change ⟪R a c *ᵥ d, e⟫_ℝ + ⟪R c d *ᵥ a, e⟫_ℝ + ⟪R d a *ᵥ c, e⟫_ℝ = 0
    rw [← inner_add_left, ← inner_add_left, hBianchi a c d, inner_zero_left]
  change kahlerRealRicciContraction b T (Complex.I • u) v = _
  rw [kahlerRicciForm_eq_neg_imaginaryCurvatureTrace b T hFirst' hLast' hBianchi']
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)]
  change -(LinearMap.toMatrix' (Matrix.toLin' (R u v))).trace.im = -(R u v).trace.im
  rw [LinearMap.toMatrix'_toLin']

end

end Uniruledness.AbelianCover
