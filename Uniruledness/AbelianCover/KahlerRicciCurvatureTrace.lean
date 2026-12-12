import Mathlib.LinearAlgebra.Trace
import Uniruledness.AbelianCover.CurvaturePairSymmetry
import Uniruledness.AbelianCover.KahlerRealOrthonormalFrame

/-!
# The pointwise Ricci form as a complex curvature trace
-/

namespace Uniruledness.AbelianCover

open scoped InnerProductSpace

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance kahlerRicciTraceRealInnerProductSpace : InnerProductSpace ℝ E :=
  InnerProductSpace.complexToReal

/-- The real covariant curvature tensor in the convention
`T(u,v,w,z) = g(R(u,v)w,z)`. -/
def kahlerCovariantCurvature (R : E → E → E →ₗ[ℂ] E) (u v w z : E) : ℝ :=
  ⟪R u v w, z⟫_ℝ

/-- Contract the first and fourth slots in the real orthonormal frame
obtained from a unitary frame. -/
def kahlerRealRicciContraction (b : OrthonormalBasis I ℂ E)
    (R : E → E → E →ₗ[ℂ] E) (u v : E) : ℝ :=
  ∑ a : I × Fin 2, kahlerCovariantCurvature R
    (kahlerRealOrthonormalFrame b a) u v (kahlerRealOrthonormalFrame b a)

/-- The imaginary part of the complex trace reads the real
off-diagonal entries in the oriented real planes. -/
theorem kahlerImaginaryTrace_eq_sum (b : OrthonormalBasis I ℂ E) (A : E →ₗ[ℂ] E) :
    (LinearMap.trace ℂ E A).im = ∑ i, ⟪A (b i), Complex.I • b i⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  change Complex.imCLM (∑ i, (LinearMap.toMatrix b.toBasis b.toBasis A) i i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  change (⟪b i, A (b i)⟫_ℂ).im = (⟪A (b i), Complex.I • b i⟫_ℂ).re
  calc
    _ = (⟪Complex.I • b i, A (b i)⟫_ℂ).re := by
      rw [inner_smul_left]
      simp [Complex.mul_re]
    _ = _ := inner_re_symm (𝕜 := ℂ) _ _

private theorem kahlerCovariantCurvature_move_complexStructure
    (R : E → E → E →ₗ[ℂ] E) (a b c d : E) :
    kahlerCovariantCurvature R a b c (Complex.I • d) =
      -kahlerCovariantCurvature R a b (Complex.I • c) d := by
  unfold kahlerCovariantCurvature
  rw [map_smul]
  change (⟪R a b c, Complex.I • d⟫_ℂ).re = -(⟪Complex.I • R a b c, d⟫_ℂ).re
  rw [inner_smul_left, inner_smul_right]
  simp [Complex.mul_re]

private theorem kahlerCovariantCurvature_complexStructure_pair
    (R : E → E → E →ₗ[ℂ] E) (a b c d : E) :
    kahlerCovariantCurvature R a b (Complex.I • c) (Complex.I • d) =
      kahlerCovariantCurvature R a b c d := by
  unfold kahlerCovariantCurvature
  rw [map_smul]
  change (⟪Complex.I • R a b c, Complex.I • d⟫_ℂ).re = (⟪R a b c, d⟫_ℂ).re
  rw [inner_smul_left, inner_smul_right]
  simp [← mul_assoc, Complex.I_mul_I]

/-- The curvature symmetries and the first Bianchi identity identify
`Ric(Ju,v)` with minus the imaginary trace of `R(u,v)`. -/
theorem kahlerRicciForm_eq_neg_imaginaryCurvatureTrace
    (b : OrthonormalBasis I ℂ E) (R : E → E → E →ₗ[ℂ] E)
    (hFirst : ∀ a b c d, kahlerCovariantCurvature R a b c d = -kahlerCovariantCurvature R b a c d)
    (hLast : ∀ a b c d, kahlerCovariantCurvature R a b c d = -kahlerCovariantCurvature R a b d c)
    (hBianchi : ∀ a b c d, kahlerCovariantCurvature R a b c d +
      kahlerCovariantCurvature R b c a d + kahlerCovariantCurvature R c a b d = 0)
    (u v : E) :
    kahlerRealRicciContraction b R (Complex.I • u) v = -(LinearMap.trace ℂ E (R u v)).im := by
  have hPair := curvaturePairSymmetry_of_bianchi (kahlerCovariantCurvature R) hFirst hLast hBianchi
  have hMixed (a b c d : E) : kahlerCovariantCurvature R a (Complex.I • b) c d =
      -kahlerCovariantCurvature R (Complex.I • a) b c d := by
    rw [hPair a (Complex.I • b) c d, kahlerCovariantCurvature_move_complexStructure,
      hPair c d (Complex.I • a) b]
  have hBoth (a b c d : E) : kahlerCovariantCurvature R (Complex.I • a) (Complex.I • b) c d =
      kahlerCovariantCurvature R a b c d := by
    rw [hPair (Complex.I • a) (Complex.I • b) c d, kahlerCovariantCurvature_complexStructure_pair,
      hPair c d a b]
  rw [kahlerRealRicciContraction, Fintype.sum_prod_type, kahlerImaginaryTrace_eq_sum b,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, kahlerRealOrthonormalFrame_real, kahlerRealOrthonormalFrame_imag,
    hMixed, hBoth, hPair (Complex.I • b i) u v (b i), hLast v (b i) (Complex.I • b i) u, neg_neg]
  change kahlerCovariantCurvature R v (b i) u (Complex.I • b i) +
    kahlerCovariantCurvature R (b i) u v (Complex.I • b i) =
      -kahlerCovariantCurvature R u v (b i) (Complex.I • b i)
  linarith [hBianchi (b i) u v (Complex.I • b i)]

end

end Uniruledness.AbelianCover
