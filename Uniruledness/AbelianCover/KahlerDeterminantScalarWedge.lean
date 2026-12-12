import Uniruledness.AbelianCover.KahlerCoordinateScalarWedge
import Uniruledness.AbelianCover.KahlerMetricCoordinateRicci

/-!
# The scalar wedge of the Hermitian logarithmic determinant curvature
-/

namespace Uniruledness.AbelianCover

open Filter Matrix ContinuousAlternatingMap
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

omit [DecidableEq I] in
private theorem twoForm_apply_curryLeft (η : TwoForm) (u v : V) :
    η ![u, v] = η.curryLeft u (fun _ => v) := by
  rw [curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The values on single-coordinate vectors identify the associated
two-form with the imaginary part of the Hermitian metric. -/
theorem hermitianCoordinateTwoForm_apply (H : Mat) (η : TwoForm)
    (hη : ∀ i j : I, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im)
    (u v : V) : η ![u, v] = (star u ⬝ᵥ (H *ᵥ v)).im := by
  have hSum (a : V) : (∑ i, Pi.single i (a i)) = a := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply]
  have hLeft : η ![u, v] = ∑ i, η ![Pi.single i (u i), v] := by
    simp only [twoForm_apply_curryLeft]
    calc
      _ = η.curryLeft (∑ i, Pi.single i (u i)) (fun _ => v) :=
        congrArg (fun a => η.curryLeft a (fun _ => v)) (hSum u).symm
      _ = _ := by rw [_root_.map_sum, ContinuousAlternatingMap.sum_apply]
  have hRight (a : V) : η ![a, v] = ∑ j, η ![a, Pi.single j (v j)] := by
    simp only [twoForm_apply_curryLeft]
    let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm
    change L (η.curryLeft a) v = ∑ j, L (η.curryLeft a) (Pi.single j (v j))
    rw [← _root_.map_sum, hSum]
  rw [hLeft]
  simp_rw [hRight (Pi.single _ _), hη]
  change (∑ i, ∑ j, Complex.imCLM (star (u i) * H i j * v j)) = Complex.imCLM (star u ⬝ᵥ (H *ᵥ v))
  simp only [dotProduct, mulVec, Finset.mul_sum, _root_.map_sum, mul_assoc]
  rfl

/-- The logarithmic determinant curvature gives the pointwise scalar-curvature
wedge formula for the associated Kähler form, with half the real Ricci trace. -/
theorem kahlerMetricCoordinateDeterminant_scalarWedge_identity [Nonempty I]
    (k : ℕ) (hDim : Fintype.card I = k + 1) (H : V → Mat) (form : V → TwoForm) (x : V)
    (hH : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z)
    (hPos : ∀ᶠ z in 𝓝 x, (H z).PosDef)
    (hClosed : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ form z ∧ extDeriv form z = 0)
    (hForm : ∀ᶠ z in 𝓝 x, ∀ i j : I, ∀ a b : ℂ,
      form z ![Pi.single i a, Pi.single j b] = (star a * H z i j * b).im) :
    let ρ := (-1 / 2 : ℝ) • extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x
    let P (s : ℝ) := (k + 1) • coordinateWedgeTwo ρ (coordinateTwoFormPower (form x) k) =
      (s / 2) • coordinateTwoFormPower (form x) (k + 1)
    let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) x
    letI : NormedAddCommGroup V := (H x).toNormedAddCommGroup hPos.self_of_nhds
    letI : SeminormedAddCommGroup V := (H x).toSeminormedAddCommGroup hPos.self_of_nhds.posSemidef
    letI : InnerProductSpace ℂ V := (H x).toInnerProductSpace hPos.self_of_nhds.posSemidef
    ∀ b : OrthonormalBasis I ℂ V,
      P (∑ a : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
        (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) := by
  let ρ : TwoForm := (-1 / 2 : ℝ) • extDeriv
    (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x
  let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) x
  have hWedge := kahlerCoordinateScalar_wedge_identity_of_basis (E := V) (I := I) k hDim
  have hDot := hermitianCoordinateTwoForm_apply (H x) (form x) hForm.self_of_nhds
  have hRicci (u v : V) := kahlerMetricCoordinateRicciForm_eq_neg_half_logDeterminantCurvature
    H form x u v hH hPos hClosed hForm
  have hSwapNeg (u v : V) : ρ ![-v, u] = ρ ![u, v] := by
    have hSwap : ![v, u] = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    have hVal : ρ ![v, u] = -ρ ![u, v] := by
      rw [hSwap]
      exact ρ.toAlternatingMap.map_swap _ Fin.zero_ne_one
    have hNeg : ρ ![-v, u] = -ρ ![v, u] := by
      simp only [twoForm_apply_curryLeft, map_neg, ContinuousAlternatingMap.neg_apply]
    rw [hNeg, hVal, neg_neg]
  letI : NormedAddCommGroup V := (H x).toNormedAddCommGroup hPos.self_of_nhds
  letI : SeminormedAddCommGroup V := (H x).toSeminormedAddCommGroup hPos.self_of_nhds.posSemidef
  letI : InnerProductSpace ℂ V := (H x).toInnerProductSpace hPos.self_of_nhds.posSemidef
  dsimp only
  intro b
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let B := kahlerRealOrthonormalFrame b
  let ric := kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
  let Q : Matrix (I × Fin 2) (I × Fin 2) ℝ := Matrix.of fun a c => ric (B a) (B c)
  have hRho (u v : V) : ρ ![u, v] = ric (Complex.I • u) v := by
    rw [show ric (Complex.I • u) v = _ from hRicci u v b]
    simp only [ρ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have hHerm (u v : V) : form x ![u, v] = (⟪u, v⟫_ℂ).im := by
    rw [hDot]
    change _ = ((H x *ᵥ v) ⬝ᵥ star u).im
    rw [dotProduct_comm]
  have hZero (i : I) : B (i, 0) = b i := kahlerRealOrthonormalFrame_real b i
  have hOne (i : I) : B (i, 1) = Complex.I • b i := kahlerRealOrthonormalFrame_imag b i
  have hKDiag (i : I) : form x ![B (i, 0), B (i, 1)] = 1 := by
    rw [hHerm, hZero, hOne, inner_smul_right, b.inner_eq_ite]
    simp
  have hKCross (u v : I × Fin 2) (h : u.1 ≠ v.1) : form x ![B u, B v] = 0 := by
    rcases u with ⟨i, p⟩
    rcases v with ⟨j, q⟩
    change i ≠ j at h
    fin_cases p <;> fin_cases q <;>
      simp [hHerm, hZero, hOne, b.inner_eq_ite, h, inner_smul_left, inner_smul_right]
  have hRDiag (i : I) : ρ ![B (i, 0), B (i, 1)] = Q (i, 1) (i, 1) := by
    rw [hRho, hZero, ← hOne]
    rfl
  have hJ (i : I) : Q (i, 0) (i, 0) = Q (i, 1) (i, 1) := by
    have hBack : Complex.I • (-B (i, 1)) = B (i, 0) := by
      rw [hOne, hZero, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [← hRDiag, ← hSwapNeg (B (i, 0)) (B (i, 1)), hRho, hBack]
    rfl
  exact hWedge B.toBasis (form x) ρ Q hJ hKDiag hKCross hRDiag

end

end Uniruledness.AbelianCover
