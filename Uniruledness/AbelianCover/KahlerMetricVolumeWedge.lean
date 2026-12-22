import Uniruledness.AbelianCover.KahlerMetricScalarIntegral
import Uniruledness.AbelianCover.KahlerVolumeWedge

/-!
# Nonvanishing of the top wedge of a positive Hermitian form
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

/-- A positive Hermitian coordinate form admits an orthonormal
real basis ordered by its complex planes. -/
theorem exists_hermitianCoordinatePlaneBasis (n : ℕ) (hDim : Fintype.card I = n)
    (H : Mat) (η : TwoForm) (hp : H.PosDef)
    (hAssoc : ∀ i j : I, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im) :
    ∃ b : Module.Basis (Fin n × Fin 2) ℝ V,
      (∀ i, b (i, 1) = Complex.I • b (i, 0)) ∧
      (∀ i, η ![b (i, 0), b (i, 1)] = 1) ∧
      (∀ u v : Fin n × Fin 2, u.1 ≠ v.1 → η ![b u, b v] = 0) := by
  have hDot := hermitianCoordinateTwoForm_apply H η hAssoc
  letI : NormedAddCommGroup V := H.toNormedAddCommGroup hp
  letI : SeminormedAddCommGroup V := H.toSeminormedAddCommGroup hp.posSemidef
  letI : InnerProductSpace ℂ V := H.toInnerProductSpace hp.posSemidef
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have hFinrank : Module.finrank ℂ V = n := by simpa using hDim
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hFinrank)
  let B := kahlerRealOrthonormalFrame b
  have hHerm (u v : V) : η ![u, v] = (⟪u, v⟫_ℂ).im := by
    rw [hDot]
    change _ = ((H *ᵥ v) ⬝ᵥ star u).im
    rw [dotProduct_comm]
  have hZero (i : Fin n) : B (i, 0) = b i := kahlerRealOrthonormalFrame_real b i
  have hOne (i : Fin n) : B (i, 1) = Complex.I • b i := kahlerRealOrthonormalFrame_imag b i
  have hDiag (i : Fin n) : η ![B (i, 0), B (i, 1)] = 1 := by
    rw [hHerm, hZero, hOne, inner_smul_right, b.inner_eq_ite]
    simp
  have hCross (u v : Fin n × Fin 2) (h : u.1 ≠ v.1) : η ![B u, B v] = 0 := by
    rcases u with ⟨i, p⟩
    rcases v with ⟨j, q⟩
    change i ≠ j at h
    fin_cases p <;> fin_cases q <;>
      simp [hHerm, hZero, hOne, b.inner_eq_ite, h, inner_smul_left, inner_smul_right]
  exact ⟨B.toBasis, fun i => (hOne i).trans (congrArg (Complex.I • ·) (hZero i).symm), hDiag, hCross⟩

/-- A positive Hermitian form has a nonzero top wedge. -/
theorem hermitianCoordinateTopWedge_ne_zero (n : ℕ) (hDim : Fintype.card I = n)
    (H : Mat) (η : TwoForm) (hp : H.PosDef)
    (hAssoc : ∀ i j : I, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im) :
    coordinateTwoFormPower η n ≠ 0 := by
  obtain ⟨b, _, hDiag, hCross⟩ := exists_hermitianCoordinatePlaneBasis n hDim H η hp hAssoc
  exact coordinateTwoFormPower_ne_zero_of_plane_basis b η hDiag hCross

/-- The scalar in the pointwise wedge identity is the real Ricci trace
in every unitary frame of the positive Hermitian metric. -/
theorem kahlerMetricCoordinateScalar_eq_realRicciTrace [Nonempty I]
    (k : ℕ) (hDim : Fintype.card I = k + 1) (H : V → Mat) (η : V → TwoForm) (x : V)
    (S : ℝ)
    (hH : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z)
    (hPos : ∀ᶠ z in 𝓝 x, (H z).PosDef)
    (hClosed : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ η z ∧ extDeriv η z = 0)
    (hAssoc : ∀ᶠ z in 𝓝 x, ∀ i j : I, ∀ a b : ℂ,
      η z ![Pi.single i a, Pi.single j b] = (star a * H z i j * b).im)
    (hS : (k + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x)
        (coordinateTwoFormPower (η x) k) = (S / 2) • coordinateTwoFormPower (η x) (k + 1)) :
    let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) x
    letI : NormedAddCommGroup V := (H x).toNormedAddCommGroup hPos.self_of_nhds
    letI : SeminormedAddCommGroup V := (H x).toSeminormedAddCommGroup hPos.self_of_nhds.posSemidef
    letI : InnerProductSpace ℂ V := (H x).toInnerProductSpace hPos.self_of_nhds.posSemidef
    ∀ b : OrthonormalBasis I ℂ V,
      S = ∑ a : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
        (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a) := by
  have hTop := hermitianCoordinateTopWedge_ne_zero (k + 1) hDim (H x) (η x)
    hPos.self_of_nhds hAssoc.self_of_nhds
  have hUnique (t : ℝ) := kahlerScalarWedge_coefficient_unique (η x) hTop (s := S) (t := t)
  have hRic := kahlerMetricCoordinateDeterminant_scalarWedge_identity k hDim H η x hH hPos hClosed hAssoc
  dsimp only
  intro b
  exact hUnique _ (hS.symm.trans (hRic b))

end

end Uniruledness.AbelianCover
