import Uniruledness.AbelianCover.KahlerCoordinateTorsion

/-!
# The Chern connection of a closed Hermitian form
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped Matrix Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Form" => V [⋀^Fin 2]→L[ℝ] ℝ

omit [DecidableEq I] in
private theorem extDeriv_twoForm_apply (ω : V → Form) (x : V)
    (hω : DifferentiableAt ℝ ω x) (u v w : V) :
    extDeriv ω x ![u, v, w] =
      fderiv ℝ (fun y => ω y ![v, w]) x u -
        fderiv ℝ (fun y => ω y ![u, w]) x v +
        fderiv ℝ (fun y => ω y ![u, v]) x w := by
  have h0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [extDeriv_apply hω, Fin.sum_univ_three, h0, h1, h2]
  norm_num
  ring

omit [DecidableEq I] in
private theorem hermitianEntry_fderiv_im (H : V → Matrix I I ℂ) (x u : V) (i j : I)
    (h : DifferentiableAt ℝ (fun y => H y i j) x) (a b : ℂ) :
    fderiv ℝ (fun y => (star a * H y i j * b).im) x u =
      (star a * hermitianDerivativeMatrix H x u i j * b).im := by
  have hd := ((h.hasFDerivAt.const_mul (star a)).mul_const b)
  have hi := Complex.imCLM.hasFDerivAt.comp x hd
  change HasFDerivAt (fun y => (star a * H y i j * b).im) _ x at hi
  rw [hi.fderiv]
  change ((b • star a • fderiv ℝ (fun y => H y i j) x) u).im =
    (star a * (fderiv ℝ (fun y => H y i j) x) u * b).im
  simp only [smul_apply, smul_eq_mul]
  rw [mul_comm b]

/-- Closedness of the Hermitian two-form gives the symmetry of the
holomorphic directional derivatives, in any complex coordinate basis. -/
theorem hermitianMatrixPartial_symm_of_closedForm
    (H : V → Matrix I I ℂ) (ω : V → Form) (x : V)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian)
    (hω : DifferentiableAt ℝ ω x)
    (hForm : ∀ᶠ y in 𝓝 x, ∀ i j : I, ∀ a b : ℂ,
      ω y ![Pi.single i a, Pi.single j b] = (star a * H y i j * b).im)
    (hClosed : extDeriv ω x = 0) (i j k : I) :
    hermitianMatrixPartial H x (Pi.single i 1) k j = hermitianMatrixPartial H x (Pi.single j 1) k i := by
  let D := hermitianDerivativeMatrix H x
  have hCycle (a b c : ℂ) :
      (star b * D (Pi.single i a) j k * c).im - (star a * D (Pi.single j b) i k * c).im +
        (star a * D (Pi.single k c) i j * b).im = 0 := by
    have hEntry (p q : I) (s t : ℂ) :
        fderiv ℝ (fun y => ω y ![Pi.single p s, Pi.single q t]) x =
          fderiv ℝ (fun y => (star s * H y p q * t).im) x :=
      EventuallyEq.fderiv_eq (𝕜 := ℝ) (hForm.mono (fun _ hy => hy p q s t))
    have h := extDeriv_twoForm_apply ω x hω (Pi.single i a) (Pi.single j b) (Pi.single k c)
    rw [hClosed, hEntry j k b c, hEntry i k a c, hEntry i j a b,
      hermitianEntry_fderiv_im H x _ j k (hH j k),
      hermitianEntry_fderiv_im H x _ i k (hH i k),
      hermitianEntry_fderiv_im H x _ i j (hH i j)] at h
    exact h.symm
  have hFlip (u : V) (p q : I) : D u p q = star (D u q p) := by
    exact (congrArg (fun A : Matrix I I ℂ => A p q)
      (hermitianDerivativeMatrix_isHermitian H x u hH hHerm).eq).symm
  have hS (p : I) : Complex.I • Pi.single p 1 = Pi.single p Complex.I := by
    ext q
    by_cases h : q = p <;> simp [Pi.single_apply, h]
  have hA := hCycle Complex.I 1 1
  have hB := hCycle 1 Complex.I 1
  have hC := hCycle 1 1 1
  have hD := hCycle Complex.I Complex.I 1
  rw [hFlip (Pi.single i Complex.I) j k, hFlip (Pi.single j 1) i k] at hA
  rw [hFlip (Pi.single i 1) j k, hFlip (Pi.single j Complex.I) i k] at hB
  rw [hFlip (Pi.single i 1) j k, hFlip (Pi.single j 1) i k] at hC
  rw [hFlip (Pi.single i Complex.I) j k, hFlip (Pi.single j Complex.I) i k] at hD
  simp [Complex.mul_im, Complex.mul_re] at hA hB hC hD
  apply Complex.ext
  · change ((2 : ℂ)⁻¹ * (D (Pi.single i 1) k j - Complex.I * D (Complex.I • Pi.single i 1) k j)).re =
      ((2 : ℂ)⁻¹ * (D (Pi.single j 1) k i - Complex.I * D (Complex.I • Pi.single j 1) k i)).re
    rw [hS, hS]
    norm_num [Complex.mul_re, Complex.sub_re, Complex.inv_re, Complex.inv_im, Complex.normSq]
    linarith
  · change ((2 : ℂ)⁻¹ * (D (Pi.single i 1) k j - Complex.I * D (Complex.I • Pi.single i 1) k j)).im =
      ((2 : ℂ)⁻¹ * (D (Pi.single j 1) k i - Complex.I * D (Complex.I • Pi.single j 1) k i)).im
    rw [hS, hS]
    norm_num [Complex.mul_im, Complex.sub_im, Complex.inv_re, Complex.inv_im, Complex.normSq]
    linarith

/-- The Hermitian connection of a Kähler metric is torsion-free
in the holomorphic coordinate frame. -/
theorem hermitianMatrixPartial_connection_torsionFree_of_closedForm
    (H : V → Matrix I I ℂ) (ω : V → Form) (x : V)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian)
    (hω : DifferentiableAt ℝ ω x)
    (hForm : ∀ᶠ y in 𝓝 x, ∀ i j : I, ∀ a b : ℂ,
      ω y ![Pi.single i a, Pi.single j b] = (star a * H y i j * b).im)
    (hClosed : extDeriv ω x = 0) (u v : V) :
    ((H x)⁻¹ * hermitianMatrixPartial H x u) *ᵥ v =
      ((H x)⁻¹ * hermitianMatrixPartial H x v) *ᵥ u :=
  hermitianMatrixPartial_connection_torsionFree H x
    (hermitianMatrixPartial_symm_of_closedForm H ω x hH hHerm hω hForm hClosed) u v

end

end Uniruledness.AbelianCover
