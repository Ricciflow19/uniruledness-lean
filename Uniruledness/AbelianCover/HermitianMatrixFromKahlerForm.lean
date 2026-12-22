import Uniruledness.AbelianCover.KahlerDeterminantScalarWedge
import Uniruledness.AbelianCover.ComplexPositiveFormPullback

/-!
# Recovering the Hermitian metric matrix from a Kähler form
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ
private abbrev TwoForm := V (I := I) [⋀^Fin 2]→L[ℝ] ℝ

omit [DecidableEq I] in
private theorem apply_curryLeft (η : TwoForm (I := I)) (u v : V (I := I)) :
    η ![u, v] = η.curryLeft u (fun _ => v) := by
  rw [curryLeft_apply_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem form_add_left (η : TwoForm (I := I)) (u v w : V (I := I)) :
    η ![u + v, w] = η ![u, w] + η ![v, w] := by
  simp only [apply_curryLeft, map_add, ContinuousAlternatingMap.add_apply]

private theorem form_smul_left (η : TwoForm (I := I)) (r : ℝ) (u v : V (I := I)) :
    η ![r • u, v] = r * η ![u, v] := by
  simp only [apply_curryLeft, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [Fintype I] [DecidableEq I] in
private theorem form_swap (η : TwoForm (I := I)) (u v : V (I := I)) :
    η ![v, u] = -η ![u, v] := by
  have h : ![v, u] = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j <;> rfl
  rw [h]
  exact η.toAlternatingMap.map_swap _ Fin.zero_ne_one

private theorem form_add_right (η : TwoForm (I := I)) (u v w : V (I := I)) :
    η ![u, v + w] = η ![u, v] + η ![u, w] := by
  rw [form_swap η (v + w) u, form_add_left, form_swap η u v, form_swap η u w]
  ring

private theorem form_smul_right (η : TwoForm (I := I)) (r : ℝ) (u v : V (I := I)) :
    η ![u, r • v] = r * η ![u, v] := by
  rw [form_swap η (r • v) u, form_smul_left, form_swap η u v]
  ring

private theorem form_complexStructure_left (η : TwoForm (I := I))
    (hJ : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (u v : V (I := I)) :
    η ![Complex.I • u, v] = -η ![u, Complex.I • v] := by
  have h := hJ u (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
  rw [show -v = (-1 : ℝ) • v by simp, form_smul_right] at h
  linarith

/-- The Hermitian matrix determined by a real (1,1) form in the
standard complex coordinate basis. -/
def hermitianMatrixFromKahlerForm (η : TwoForm (I := I)) : Matrix I I ℂ :=
  fun i j => (η ![Pi.single i 1, Complex.I • Pi.single j 1] : ℂ) +
    (η ![Pi.single i 1, Pi.single j 1] : ℂ) * Complex.I

private theorem single_re_add_im (i : I) (a : ℂ) :
    Pi.single i a = (a.re • (Pi.single i (1 : ℂ) : I → ℂ) : I → ℂ) +
      (a.im • (Complex.I • (Pi.single i (1 : ℂ) : I → ℂ) : I → ℂ) : I → ℂ) := by
  ext j
  by_cases h : j = i
  · subst j
    simpa [Complex.real_smul] using (Complex.re_add_im a).symm
  · simp [Pi.single_eq_of_ne h]

/-- The recovered matrix has precisely the given Kähler form. -/
theorem hermitianMatrixFromKahlerForm_assoc (η : TwoForm (I := I))
    (hJ : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (i j : I) (a b : ℂ) :
    η ![Pi.single i a, Pi.single j b] = (star a * hermitianMatrixFromKahlerForm η i j * b).im := by
  rw [single_re_add_im i a, single_re_add_im j b]
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hJ,
    form_complexStructure_left η hJ, hermitianMatrixFromKahlerForm, Complex.mul_im, Complex.mul_re,
    Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Positivity on complex lines gives a positive definite Hermitian matrix. -/
theorem hermitianMatrixFromKahlerForm_posDef (η : TwoForm (I := I))
    (hJ : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (hPos : PositiveOnComplexLines η) :
    (hermitianMatrixFromKahlerForm η).PosDef := by
  let H := hermitianMatrixFromKahlerForm η
  have hHerm : H.IsHermitian := by
    change Hᴴ = H
    ext i j
    have hRe : η ![Pi.single j 1, Complex.I • Pi.single i 1] =
        η ![Pi.single i 1, Complex.I • Pi.single j 1] := by
      calc
        _ = -η ![Complex.I • Pi.single i 1, Pi.single j 1] :=
          form_swap η (Complex.I • Pi.single i 1) (Pi.single j 1)
        _ = _ := by rw [form_complexStructure_left η hJ, neg_neg]
    simp [H, hermitianMatrixFromKahlerForm, Matrix.conjTranspose_apply,
      hRe, form_swap η (Pi.single i 1) (Pi.single j 1)]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv => ?_⟩
  let D := star v ⬝ᵥ (H *ᵥ v)
  have hD : star D = D := hHerm.star_dotProduct_mulVec_comm v v
  have hIm : D.im = 0 := by
    have h := congrArg Complex.im hD
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have hRe : η ![v, Complex.I • v] = D.re := by
    rw [hermitianCoordinateTwoForm_apply H η (hermitianMatrixFromKahlerForm_assoc η hJ), mulVec_smul,
      dotProduct_smul]
    change (Complex.I * D).im = D.re
    simp [Complex.mul_im]
  exact Complex.lt_def.mpr ⟨hRe ▸ hPos v hv, hIm.symm⟩

/-- Smooth families of Kähler forms give smooth families of Hermitian matrices. -/
theorem hermitianMatrixFromKahlerForm_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {n : ℕ∞ω} {η : X → TwoForm (I := I)} (hη : ContDiffOn ℝ n η s) :
    ContDiffOn ℝ n (fun x => hermitianMatrixFromKahlerForm (η x)) s := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  let D := ContinuousAlternatingMap.apply ℝ (I → ℂ) ℝ ![Pi.single i 1, Complex.I • Pi.single j 1]
  let E := ContinuousAlternatingMap.apply ℝ (I → ℂ) ℝ ![Pi.single i 1, Pi.single j 1]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (D.contDiff.comp_contDiffOn hη)).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (E.contDiff.comp_contDiffOn hη)).mul contDiffOn_const)

end

end Uniruledness.AbelianCover
