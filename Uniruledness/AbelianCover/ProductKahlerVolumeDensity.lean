import Uniruledness.AbelianCover.StandardHermitianRealBasis
import Uniruledness.AbelianCover.ProductHermitianDeterminantCurvature
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Factorization of the volume density of a split Kähler form
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix
open scoped ComplexOrder

noncomputable section

private abbrev T (n : ℕ) := Fin n → ℂ

/-- Separate the two complex coordinate blocks. -/
def productHermitianCoordinateEquiv (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 ℂ] (n m : ℕ) :
    (Fin n ⊕ Fin m → ℂ) ≃L[𝕜] T n × T m :=
  ContinuousLinearEquiv.sumPiEquivProdPi 𝕜 (Fin n) (Fin m) (fun _ => ℂ)

/-- The real volume basis obtained by keeping the oriented complex
planes of the first factor before those of the second. -/
def productHermitianRealBasis (n m : ℕ) : Module.Basis (Fin (2 * (n + m))) ℝ (T n × T m) :=
  (standardHermitianRealBasis (finSumFinEquiv (m := n) (n := m)).symm).map
    (productHermitianCoordinateEquiv ℝ n m).toLinearEquiv

private theorem productHermitianCoordinateEquiv_single_inl {n m : ℕ} (i : Fin n) (a : ℂ) :
    productHermitianCoordinateEquiv ℝ n m (Pi.single (Sum.inl i) a) = (Pi.single i a, 0) := by
  apply Prod.ext
  · funext j
    change (Pi.single (Sum.inl i) a : Fin n ⊕ Fin m → ℂ) (Sum.inl j) = (Pi.single i a : T n) j
    simp [Pi.single_apply]
  · funext j
    change (Pi.single (Sum.inl i) a : Fin n ⊕ Fin m → ℂ) (Sum.inr j) = 0
    simp

private theorem productHermitianCoordinateEquiv_single_inr {n m : ℕ} (i : Fin m) (a : ℂ) :
    productHermitianCoordinateEquiv ℝ n m (Pi.single (Sum.inr i) a) = (0, Pi.single i a) := by
  apply Prod.ext
  · funext j
    change (Pi.single (Sum.inr i) a : Fin n ⊕ Fin m → ℂ) (Sum.inl j) = 0
    simp
  · funext j
    change (Pi.single (Sum.inr i) a : Fin n ⊕ Fin m → ℂ) (Sum.inr j) = (Pi.single i a : T m) j
    simp [Pi.single_apply]

private theorem twoForm_apply_zero_first {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : X [⋀^Fin 2]→L[ℝ] ℝ) (v : X) : η ![0, v] = 0 :=
  η.toAlternatingMap.map_coord_zero (m := ![0, v]) 0 rfl

private theorem twoForm_apply_zero_second {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : X [⋀^Fin 2]→L[ℝ] ℝ) (v : X) : η ![v, 0] = 0 :=
  η.toAlternatingMap.map_coord_zero (m := ![v, 0]) 1 rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 16000000 in
/-- The normalized top wedge of a split Kähler form is the product of
the determinant densities of the two factor metrics. -/
theorem productKahlerVolumeDensity_eq {n m : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (hH : H.PosDef) (hK : K.PosDef)
    (η : T n [⋀^Fin 2]→L[ℝ] ℝ) (ξ : T m [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ∀ i j : Fin n, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im)
    (hξ : ∀ i j : Fin m, ∀ a b : ℂ, ξ ![Pi.single i a, Pi.single j b] = (star a * K i j * b).im) :
    let ω := η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (T n) (T m)) +
      ξ.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (T n) (T m))
    coordinateTwoFormPower ω (n + m) (productHermitianRealBasis n m) =
      ((n + m).factorial : ℝ) * (H.det.re * K.det.re) := by
  intro ω
  let L := (productHermitianCoordinateEquiv ℝ n m).toContinuousLinearMap
  let u := ω.compContinuousLinearMap L
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  have hU (x y : Fin n ⊕ Fin m → ℂ) :
      u ![x, y] = η ![(L x).1, (L y).1] + ξ ![(L x).2, (L y).2] := by
    change (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (T n) (T m)) +
      ξ.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (T n) (T m))) (L ∘ ![x, y]) = _
    have h (f : (T n × T m) → (T n)) : f ∘ L ∘ ![x, y] = ![f (L x), f (L y)] := by
      funext i
      fin_cases i <;> rfl
    have h' (f : (T n × T m) → (T m)) : f ∘ L ∘ ![x, y] = ![f (L x), f (L y)] := by
      funext i
      fin_cases i <;> rfl
    exact congrArg₂ (· + ·) (congrArg η (h Prod.fst)) (congrArg ξ (h' Prod.snd))
  have hAssoc (i j : Fin n ⊕ Fin m) (a b : ℂ) :
      u ![Pi.single i a, Pi.single j b] = (star a * (Matrix.fromBlocks H 0 0 K) i j * b).im := by
    rw [hU]
    change η ![(productHermitianCoordinateEquiv ℝ n m (Pi.single i a)).1,
        (productHermitianCoordinateEquiv ℝ n m (Pi.single j b)).1] +
      ξ ![(productHermitianCoordinateEquiv ℝ n m (Pi.single i a)).2,
        (productHermitianCoordinateEquiv ℝ n m (Pi.single j b)).2] = _
    cases i <;> cases j <;>
      simp [productHermitianCoordinateEquiv_single_inl, productHermitianCoordinateEquiv_single_inr,
        twoForm_apply_zero_first, twoForm_apply_zero_second, hη, hξ]
  have h := hermitianCoordinateTopWedge_apply_standard e _ u (hermitianFromBlocks_posDef hH hK) hAssoc
  rw [hermitianFromBlocks_det_re hH.isHermitian, ← standardHermitianRealBasis_apply_eq_planeOrderedFrame] at h
  change (coordinateTwoFormPower (ω.compContinuousLinearMap L) (n + m)) (standardHermitianRealBasis e) = _ at h
  rw [coordinateTwoFormPower_pullback] at h
  change (coordinateTwoFormPower ω (n + m)) (L ∘ standardHermitianRealBasis e) = _ at h
  have hB : L ∘ standardHermitianRealBasis e = ⇑(productHermitianRealBasis n m) := by
    funext j
    rw [productHermitianRealBasis, Module.Basis.map_apply]
    rfl
  rwa [hB] at h

end

end Uniruledness.AbelianCover
