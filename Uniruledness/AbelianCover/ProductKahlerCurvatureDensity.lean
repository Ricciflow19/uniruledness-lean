import Uniruledness.AbelianCover.ProductKahlerWedgeTrace
import Uniruledness.AbelianCover.ProductKahlerVolumeDensity

/-!
# The top-degree mixed curvature density on a Kähler product
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix
open scoped ComplexOrder BigOperators

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℕ) :=
  X [⋀^Fin r]→L[ℝ] ℝ

/-- Reindex the product integration basis by its total complex dimension. -/
def productHermitianRealBasisOfDim {n m N : ℕ} (h : n + m = N) :
    Module.Basis (Fin (2 * N)) ℝ (V n × V m) :=
  (productHermitianRealBasis n m).reindex (finCongr (congrArg (2 * ·) h))

private theorem productKahlerVolumeDensity_eq_of_dim {n m N : ℕ} (h : n + m = N)
    (H : Matrix (Fin n) (Fin n) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (hH : H.PosDef) (hK : K.PosDef)
    (η : Form (V n) 2) (ξ : Form (V m) 2)
    (hη : ∀ i j : Fin n, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im)
    (hξ : ∀ i j : Fin m, ∀ a b : ℂ, ξ ![Pi.single i a, Pi.single j b] = (star a * K i j * b).im) :
    let ω := η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (V n) (V m)) +
      ξ.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (V n) (V m))
    coordinateTwoFormPower ω N (productHermitianRealBasisOfDim h) =
      (N.factorial : ℝ) * (H.det.re * K.det.re) := by
  subst N
  simpa only [productHermitianRealBasisOfDim, finCongr_refl, Module.Basis.reindex_refl] using
    productKahlerVolumeDensity_eq H K hH hK η ξ hη hξ

private theorem div_factorial_eq_of_coeff {A s D : ℝ} {k : ℕ}
    (h : (↑k + 1 : ℝ) * A = s * ((k + 1).factorial : ℝ) * D) :
    A / (k.factorial : ℝ) = s * D := by
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk : (↑k + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
  apply (div_eq_iff hf).mpr
  apply mul_left_cancel₀ hk
  linear_combination h

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed curvature density of a split Kähler metric and a
two-form from the first factor factors as the mixed density and the
second factor's volume density, with the usual factorial normalization. -/
theorem productKahlerCurvatureDensity_factorization {k m : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (hH : H.PosDef) (hK : K.PosDef)
    (η ρ : Form (V (k + 1)) 2) (ξ : Form (V m) 2)
    (hη : ∀ i j : Fin (k + 1), ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im)
    (hξ : ∀ i j : Fin m, ∀ a b : ℂ, ξ ![Pi.single i a, Pi.single j b] = (star a * K i j * b).im) :
    let ω := η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (V (k + 1)) (V m)) +
      ξ.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (V (k + 1)) (V m))
    let R := ρ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (V (k + 1)) (V m))
    let b := productHermitianRealBasisOfDim (Nat.add_right_comm k 1 m)
    coordinateWedgeTwo R (coordinateTwoFormPower ω (k + m)) b / ((k + m).factorial : ℝ) =
      (coordinateWedgeTwo ρ (coordinateTwoFormPower η k) (standardHermitianRealBasis (Equiv.refl (Fin (k + 1)))) /
        (k.factorial : ℝ)) * K.det.re := by
  intro ω R b
  obtain ⟨L, _, hDL, hCL⟩ := exists_hermitianCoordinatePlaneBasis (k + 1) (Fintype.card_fin _)
    H η hH hη
  obtain ⟨P, _, hDP, hCP⟩ := exists_hermitianCoordinatePlaneBasis m (Fintype.card_fin _)
    K ξ hK hξ
  let s := ∑ i, ρ ![L (i, 0), L (i, 1)]
  let a := standardHermitianRealBasis (Equiv.refl (Fin (k + 1)))
  have hL : _ = s • coordinateTwoFormPower η (k + 1) :=
    coordinateWedgeTwo_eq_planeTrace k (Fintype.card_fin _) L η ρ hDL hCL
  have hP : _ = s • coordinateTwoFormPower ω (k + m + 1) :=
    productKahlerWedge_trace_fst L P η ρ ξ s hDL hCL hDP hCP hL
  have hLV : coordinateTwoFormPower η (k + 1) a = ((k + 1).factorial : ℝ) * H.det.re := by
    rw [show ⇑a = _ from standardHermitianRealBasis_apply_eq_planeOrderedFrame (Equiv.refl _)]
    exact hermitianCoordinateTopWedge_apply_standard (Equiv.refl _) H η hH hη
  have hPV : coordinateTwoFormPower ω (k + m + 1) b =
      ((k + m + 1).factorial : ℝ) * (H.det.re * K.det.re) :=
    productKahlerVolumeDensity_eq_of_dim (Nat.add_right_comm k 1 m) H K hH hK η ξ hη hξ
  let eL := ContinuousAlternatingMap.apply ℝ (V (k + 1)) ℝ a
  let eP := ContinuousAlternatingMap.apply ℝ (V (k + 1) × V m) ℝ b
  have hLE := congrArg eL hL
  have hPE := congrArg eP hP
  simp only [map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul, Nat.cast_succ] at hLE hPE
  change (↑k + 1 : ℝ) * coordinateWedgeTwo ρ (coordinateTwoFormPower η k) a =
    s * coordinateTwoFormPower η (k + 1) a at hLE
  change (↑(k + m) + 1 : ℝ) * coordinateWedgeTwo R (coordinateTwoFormPower ω (k + m)) b =
    s * coordinateTwoFormPower ω (k + m + 1) b at hPE
  rw [hLV, ← mul_assoc] at hLE
  rw [hPV, ← mul_assoc] at hPE
  change coordinateWedgeTwo R (coordinateTwoFormPower ω (k + m)) b / ((k + m).factorial : ℝ) =
    (coordinateWedgeTwo ρ (coordinateTwoFormPower η k) a / (k.factorial : ℝ)) * K.det.re
  rw [div_factorial_eq_of_coeff hLE, div_factorial_eq_of_coeff hPE, mul_assoc]

end

end Uniruledness.AbelianCover
