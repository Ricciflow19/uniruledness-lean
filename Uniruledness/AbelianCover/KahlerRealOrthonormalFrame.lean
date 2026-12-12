import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# A real orthonormal frame adapted to the complex structure
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators InnerProductSpace

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance kahlerRealInnerProductSpace : InnerProductSpace ℝ E :=
  InnerProductSpace.complexToReal

private def kahlerRealFrameVector (b : OrthonormalBasis I ℂ E) (a : I × Fin 2) : E :=
  if a.2 = 0 then b a.1 else Complex.I • b a.1

private theorem kahlerRealFrameVector_orthonormal (b : OrthonormalBasis I ℂ E) :
    Orthonormal ℝ (kahlerRealFrameVector b) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, a⟩ ⟨j, c⟩
  change (inner ℂ (kahlerRealFrameVector b (i, a)) (kahlerRealFrameVector b (j, c))).re = _
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  by_cases hij : i = j
  · subst j
    fin_cases a <;> fin_cases c <;>
      simp [kahlerRealFrameVector, inner_smul_left, inner_smul_right, norm_smul, b.norm_eq_one]
  · fin_cases a <;> fin_cases c <;>
      simp [kahlerRealFrameVector, inner_smul_left, inner_smul_right, h, hij]

private theorem kahlerRealFrameVector_spans (b : OrthonormalBasis I ℂ E) :
    ⊤ ≤ Submodule.span ℝ (Set.range (kahlerRealFrameVector b)) := by
  intro x _
  let S := Submodule.span ℝ (Set.range (kahlerRealFrameVector b))
  change x ∈ S
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  let c := b.repr x i
  have hReal : b i ∈ S := by
    exact Submodule.subset_span ⟨(i, 0), by simp [kahlerRealFrameVector]⟩
  have hImag : Complex.I • b i ∈ S := by
    exact Submodule.subset_span ⟨(i, 1), by simp [kahlerRealFrameVector]⟩
  have hSplit : c • b i = c.re • b i + c.im • (Complex.I • b i) := by
    nth_rw 1 [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
    rfl
  change c • b i ∈ S
  rw [hSplit]
  exact S.add_mem (S.smul_mem c.re hReal) (S.smul_mem c.im hImag)

/-- A unitary basis gives a real orthonormal basis whose vectors are
ordered in the planes `(v, Jv)`. -/
def kahlerRealOrthonormalFrame (b : OrthonormalBasis I ℂ E) : OrthonormalBasis (I × Fin 2) ℝ E :=
  OrthonormalBasis.mk (kahlerRealFrameVector_orthonormal b) (kahlerRealFrameVector_spans b)

theorem kahlerRealOrthonormalFrame_real (b : OrthonormalBasis I ℂ E) (i : I) :
    kahlerRealOrthonormalFrame b (i, 0) = b i := by
  change OrthonormalBasis.mk (kahlerRealFrameVector_orthonormal b) (kahlerRealFrameVector_spans b)
    (i, 0) = _
  rw [OrthonormalBasis.coe_mk]
  simp [kahlerRealFrameVector]

theorem kahlerRealOrthonormalFrame_imag (b : OrthonormalBasis I ℂ E) (i : I) :
    kahlerRealOrthonormalFrame b (i, 1) = Complex.I • b i := by
  change OrthonormalBasis.mk (kahlerRealFrameVector_orthonormal b) (kahlerRealFrameVector_spans b)
    (i, 1) = _
  rw [OrthonormalBasis.coe_mk]
  simp [kahlerRealFrameVector]

end

end Uniruledness.AbelianCover
