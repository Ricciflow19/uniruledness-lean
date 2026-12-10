import Mathlib.RingTheory.Localization.Away.Basic
import Uniruledness.AbelianCover.FermatTwoParameterSecants

/-!
# A morphism from the secant parameter open to the affine Fermat cubic
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]

theorem fermatAffineSecant_map (f : A →+* B) (ξ a b : A) (i : Fin 4) :
    f (fermatAffineSecant ξ a b i) = fermatAffineSecant (f ξ) (f a) (f b) i := by
  fin_cases i <;> simp [fermatAffineSecant, cubicSecantThird, cubicSecantLeft, cubicSecantRight,
    Fin.sum_univ_four, fermatFirstLine, fermatSecondLine]

variable {K : Type*} [Field K] [CharZero K]

private abbrev P := MvPolynomial (Fin 2) K

/-- The universal secant coordinates in two polynomial parameters. -/
def fermatAffineSecantPolynomial (ξ : K) : Fin 4 → P (K := K) :=
  fermatAffineSecant (MvPolynomial.C ξ) (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem fermatAffineSecantPolynomial_equation {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    fermatCubic (fermatAffineSecantPolynomial ξ) = 0 := by
  have h : (MvPolynomial.C ξ : P (K := K)) ^ 3 = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
  exact cubicSecantThird_on_cubic _ _ (fermatFirstLine_on_cubic _ _) (fermatSecondLine_on_cubic h _ _)

theorem fermatAffineSecantPolynomial_fourth_ne_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    fermatAffineSecantPolynomial ξ 3 ≠ 0 := by
  let t : Fin 2 → K := ![1, 0]
  let e := MvPolynomial.eval t
  have hR : cubicSecantRight (fermatFirstLine (1 : K) 1) (fermatSecondLine ξ 1 0) = 1 - ξ ^ 2 := by
    simp only [cubicSecantRight, Fin.sum_univ_four]
    change 1 * (1 : K) ^ 2 + (-1) * (-ξ * 1) ^ 2 + 1 * 0 ^ 2 + (-1) * (-ξ * 0) ^ 2 = _
    ring
  have hξ₂ : ξ ^ 2 ≠ 1 := fun h => (by decide : ¬ (3 : ℕ) ∣ 2) (hξ.dvd_of_pow_eq_one 2 h)
  have h : fermatAffineSecant ξ 1 0 3 ≠ 0 := by
    unfold fermatAffineSecant cubicSecantThird
    rw [hR]
    change (1 - ξ ^ 2) * (-1) + _ * (-ξ * 0) ≠ 0
    simp [(sub_ne_zero.mpr (Ne.symm hξ₂) : 1 - ξ ^ 2 ≠ 0)]
  intro hz
  have he := fermatAffineSecant_map e (MvPolynomial.C ξ) (MvPolynomial.X 0) (MvPolynomial.X 1) 3
  change e (fermatAffineSecantPolynomial ξ 3) = _ at he
  simp only [hz, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, t] at he
  exact h he.symm

/-- The affine chart of the Fermat cubic where the fourth coordinate is one. -/
def fermatAffineEquation : MvPolynomial (Fin 3) K :=
  (∑ i, MvPolynomial.X i ^ 3) + 1

abbrev FermatAffineChart :=
  MvPolynomial (Fin 3) K ⧸ Ideal.span ({fermatAffineEquation (K := K)} : Set (MvPolynomial (Fin 3) K))

abbrev FermatSecantParameterOpen (ξ : K) := Localization.Away (fermatAffineSecantPolynomial ξ 3)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized secant formulas are regular on the principal open
where the fourth coordinate is invertible. -/
def fermatSecantAffineChartHom {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    FermatAffineChart (K := K) →ₐ[K] FermatSecantParameterOpen ξ := by
  let w := fermatAffineSecantPolynomial ξ
  let T := FermatSecantParameterOpen ξ
  let d : Submonoid.powers (w 3) := ⟨w 3, ⟨1, pow_one _⟩⟩
  let z := algebraMap (P (K := K)) T (w 3)
  let v (i : Fin 3) := IsLocalization.mk' T (w i.castSucc) d
  letI : IsDomain T := Localization.Away.isDomain (fermatAffineSecantPolynomial_fourth_ne_zero hξ)
  have hz : z ≠ 0 := (IsLocalization.map_units T d).ne_zero
  have hV (i : Fin 3) : v i * z = algebraMap (P (K := K)) T (w i.castSucc) :=
    IsLocalization.mk'_spec T (w i.castSucc) d
  have hAll : ∑ i : Fin 4, (algebraMap (P (K := K)) T (w i)) ^ 3 = 0 := by
    have h := congrArg (algebraMap (P (K := K)) T) (fermatAffineSecantPolynomial_equation hξ)
    simpa only [fermatCubic, map_sum, map_pow, map_zero] using h
  rw [Fin.sum_univ_castSucc] at hAll
  have hTerm (i : Fin 3) : (algebraMap (P (K := K)) T (w i.castSucc)) ^ 3 = v i ^ 3 * z ^ 3 := by
    rw [← hV, mul_pow]
  simp only [hTerm, show (algebraMap (P (K := K)) T (w (Fin.last 3))) = z from rfl] at hAll
  rw [← Finset.sum_mul, ← add_one_mul] at hAll
  have hEq : (∑ i, v i ^ 3) + 1 = 0 := (mul_eq_zero.mp hAll).resolve_right (pow_ne_zero 3 hz)
  let g := MvPolynomial.aeval v
  have hGen : g (fermatAffineEquation (K := K)) = 0 := by
    simpa [fermatAffineEquation, g] using hEq
  have hI : Ideal.span {fermatAffineEquation (K := K)} ≤ RingHom.ker g.toRingHom :=
    Ideal.span_singleton_le_iff_mem.mpr (RingHom.mem_ker.mpr hGen)
  exact Ideal.Quotient.liftₐ _ g (fun s hs => RingHom.mem_ker.mp (hI hs))

end

end Uniruledness.AbelianCover
