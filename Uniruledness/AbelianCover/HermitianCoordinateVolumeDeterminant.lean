import Uniruledness.AbelianCover.KahlerMetricVolumeWedge
import Uniruledness.AbelianCover.CoordinateTopFormChangeOfVariables
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The determinant density of Hermitian coordinate volume
-/

namespace Uniruledness.AbelianCover

open Complex Matrix ContinuousAlternatingMap
open scoped BigOperators ComplexOrder InnerProductSpace

noncomputable section

private theorem planeOrderedFrame_map {X Y : Type*} (f : X → Y) {n : ℕ} (v : Fin n → Fin 2 → X) :
    planeOrderedFrame (fun i a => f (v i a)) = f ∘ planeOrderedFrame v := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
    exact congrFun (ih (fun i a => v i.succ a)) k

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

/-- The real frame of the standard complex coordinate planes in the chosen order. -/
def standardHermitianPlaneFrame {n : ℕ} (e : Fin n ≃ I) (i : Fin n) (a : Fin 2) : V :=
  if a = 0 then Pi.single (e i) 1 else Complex.I • Pi.single (e i) 1

set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- The top power of the Kähler form in the standard real coordinate frame
is the dimension factorial times the real Hermitian determinant. -/
theorem hermitianCoordinateTopWedge_apply_standard {n : ℕ} (e : Fin n ≃ I)
    (H : Mat) (η : TwoForm) (hp : H.PosDef)
    (hAssoc : ∀ i j : I, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im) :
    coordinateTwoFormPower η n (planeOrderedFrame (standardHermitianPlaneFrame e)) =
      (Nat.factorial n : ℝ) * H.det.re := by
  let Θ := coordinateTwoFormPower η n
  let S := planeOrderedFrame (standardHermitianPlaneFrame e)
  have hCard : Fintype.card I = n := by simpa using (Fintype.card_congr e).symm
  have hDim : Module.finrank ℂ V = n := by simpa using hCard
  have hDimR : Module.finrank ℝ V = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp [hCard, Nat.mul_comm]
  let eR := Module.finBasisOfFinrankEq ℝ V hDimR
  have hEval := coordinateTwoFormPower_apply_of_plane_basis (E := V) (n := n)
  have hDot := hermitianCoordinateTwoForm_apply H η hAssoc
  letI : NormedAddCommGroup V := H.toNormedAddCommGroup hp
  letI : SeminormedAddCommGroup V := H.toSeminormedAddCommGroup hp.posSemidef
  letI : InnerProductSpace ℂ V := H.toInnerProductSpace hp.posSemidef
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hDim)
  let B := kahlerRealOrthonormalFrame b
  let c := (Pi.basisFun ℂ I).reindex e.symm
  let C := c.equiv b.toBasis (Equiv.refl (Fin n))
  let R := C.restrictScalars ℝ
  let M := C.toLinearMap.toMatrix'
  have hC (i : Fin n) : C (Pi.single (e i) 1) = b i := by
    have hci : c i = Pi.single (e i) 1 := by
      simp [c, Pi.basisFun_apply]
    rw [← hci]
    exact Module.Basis.equiv_apply _ _ _ _
  have hB₀ (i : Fin n) : B (i, 0) = b i := kahlerRealOrthonormalFrame_real b i
  have hB₁ (i : Fin n) : B (i, 1) = Complex.I • b i := kahlerRealOrthonormalFrame_imag b i
  have hB (i : Fin n) (a : Fin 2) : B (i, a) = C (standardHermitianPlaneFrame e i a) := by
    fin_cases a <;> simp [standardHermitianPlaneFrame, hB₀, hB₁, hC]
  have hFrame : planeOrderedFrame (fun i a => B (i, a)) = R.toLinearMap ∘ S := by
    simp_rw [hB]
    exact planeOrderedFrame_map C (standardHermitianPlaneFrame e)
  have hHerm (u v : V) : η ![u, v] = (⟪u, v⟫_ℂ).im := by
    rw [hDot]
    change _ = ((H *ᵥ v) ⬝ᵥ star u).im
    rw [dotProduct_comm]
  have hDiag (i : Fin n) : η ![B (i, 0), B (i, 1)] = 1 := by
    rw [hHerm, hB₀, hB₁, inner_smul_right, b.inner_eq_ite]
    simp
  have hCross (i j : Fin n × Fin 2) (hij : i.1 ≠ j.1) : η ![B i, B j] = 0 := by
    obtain ⟨i, u⟩ := i
    obtain ⟨j, v⟩ := j
    change i ≠ j at hij
    fin_cases u <;> fin_cases v <;>
      simp [hHerm, hB₀, hB₁, b.inner_eq_ite, hij, inner_smul_left, inner_smul_right]
  have hVolume := hEval B.toBasis η hDiag hCross
  change Θ (planeOrderedFrame (fun i a => B (i, a))) = _ at hVolume
  rw [hFrame] at hVolume
  have hVolDet : Θ (R.toLinearMap ∘ S) = LinearMap.det R.toLinearMap * Θ S := by
    have h := AlternatingMap.eq_smul_basis_det eR Θ.toAlternatingMap
    have h₁ := congrArg (fun a : V [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ => a (R.toLinearMap ∘ S)) h
    have h₂ := congrArg (fun a : V [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ => a S) h
    change Θ (R.toLinearMap ∘ S) = Θ eR * eR.det (R.toLinearMap ∘ S) at h₁
    change Θ S = Θ eR * eR.det S at h₂
    rw [h₁, h₂, Module.Basis.det_comp]
    ring
  rw [hVolDet] at hVolume
  have hCol (i : I) : (fun j => M j i) = b (e.symm i) := by
    funext j
    change C (Pi.single i 1) j = b (e.symm i) j
    exact congrFun (show C (Pi.single i 1) = b (e.symm i) by simpa only [e.apply_symm_apply] using hC (e.symm i)) j
  have hGram : Mᴴ * H * M = 1 := by
    ext i j
    calc
      (Mᴴ * H * M) i j = (fun u => star (M u i)) ⬝ᵥ (H *ᵥ fun v => M v j) := by
        rw [Matrix.mul_assoc]
        rfl
      _ = ⟪b (e.symm i), b (e.symm j)⟫_ℂ := by
        change (star (fun u => M u i)) ⬝ᵥ (H *ᵥ fun v => M v j) = _
        rw [hCol i, hCol j]
        change _ = (H *ᵥ b (e.symm j)) ⬝ᵥ star (b (e.symm i))
        exact dotProduct_comm _ _
      _ = (1 : Mat) i j := by simp [b.inner_eq_ite, Matrix.one_apply]
  have hDet := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hDet
  have hRealDet : LinearMap.det R.toLinearMap * H.det.re = 1 := by
    change LinearMap.det (C.toLinearMap.restrictScalars ℝ) * H.det.re = 1
    rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq, ← LinearMap.det_toMatrix']
    change Complex.normSq M.det * H.det.re = 1
    have h := congrArg Complex.re hDet
    have hMul : star M.det * H.det * M.det = (Complex.normSq M.det : ℂ) * H.det := by
      rw [Complex.normSq_eq_conj_mul_self]
      change star M.det * H.det * M.det = (star M.det * M.det) * H.det
      ring
    simpa only [hMul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] using h
  change Θ S = _
  calc
    Θ S = (LinearMap.det R.toLinearMap * H.det.re) * Θ S := by rw [hRealDet, one_mul]
    _ = (LinearMap.det R.toLinearMap * Θ S) * H.det.re := by ring
    _ = _ := by rw [hVolume]

end

end Uniruledness.AbelianCover
