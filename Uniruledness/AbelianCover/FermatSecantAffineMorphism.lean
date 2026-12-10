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

theorem fermatAffineSecantPolynomial_aeval {B : Type*} [CommRing B] [Algebra K B]
    (ξ : K) (x : Fin 2 → B) (i : Fin 4) :
    MvPolynomial.aeval x (fermatAffineSecantPolynomial ξ i) =
      fermatAffineSecant (algebraMap K B ξ) (x 0) (x 1) i := by
  simpa [fermatAffineSecantPolynomial] using
    fermatAffineSecant_map (MvPolynomial.aeval x).toRingHom (MvPolynomial.C ξ)
      (MvPolynomial.X 0) (MvPolynomial.X 1) i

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
    simp [sub_ne_zero.mpr hξ₂]
  intro hz
  have he := fermatAffineSecant_map e (MvPolynomial.C ξ) (MvPolynomial.X 0) (MvPolynomial.X 1) 3
  change e (fermatAffineSecantPolynomial ξ 3) = _ at he
  simp [hz, e, t] at he
  exact h he.symm

/-- The affine chart of the Fermat cubic where the fourth coordinate is one. -/
def fermatAffineEquation : MvPolynomial (Fin 3) K :=
  (∑ i, MvPolynomial.X i ^ 3) + 1

abbrev FermatAffineChart :=
  MvPolynomial (Fin 3) K ⧸ Ideal.span ({fermatAffineEquation (K := K)} : Set (MvPolynomial (Fin 3) K))

/-- The three affine coordinate functions on the Fermat chart. -/
def fermatAffineChartCoordinate (i : Fin 3) : FermatAffineChart (K := K) :=
  Ideal.Quotient.mkₐ K _ (MvPolynomial.X i)

/-- Evaluate the affine chart at a tuple satisfying the cubic equation. -/
def fermatAffineChartHomOfPoint {B : Type*} [CommRing B] [Algebra K B]
    (v : Fin 3 → B) (hv : (∑ i, v i ^ 3) + 1 = 0) : FermatAffineChart (K := K) →ₐ[K] B := by
  let g : MvPolynomial (Fin 3) K →ₐ[K] B := MvPolynomial.aeval v
  have hGen : g (fermatAffineEquation (K := K)) = 0 := by
    simpa [fermatAffineEquation, g] using hv
  have hI : Ideal.span {fermatAffineEquation (K := K)} ≤ RingHom.ker g.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr hGen
  exact Ideal.Quotient.liftₐ _ g (fun s hs => RingHom.mem_ker.mp (hI hs))

@[simp]
theorem fermatAffineChartHomOfPoint_coordinate {B : Type*} [CommRing B] [Algebra K B]
    (v : Fin 3 → B) (hv : (∑ i, v i ^ 3) + 1 = 0) (i : Fin 3) :
    fermatAffineChartHomOfPoint (K := K) v hv (fermatAffineChartCoordinate (K := K) i) = v i := by
  change MvPolynomial.aeval v (MvPolynomial.X i) = v i
  exact MvPolynomial.aeval_X v i

/-- Functions out of the Fermat chart are determined by the coordinates. -/
theorem fermatAffineChartHom_ext {B : Type*} [CommRing B] [Algebra K B]
    {f g : FermatAffineChart (K := K) →ₐ[K] B}
    (h : ∀ i, f (fermatAffineChartCoordinate i) = g (fermatAffineChartCoordinate i)) : f = g := by
  let q : MvPolynomial (Fin 3) K →ₐ[K] FermatAffineChart (K := K) := Ideal.Quotient.mkₐ K _
  have hComp : f.comp q = g.comp q := MvPolynomial.algHom_ext h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun hComp y

abbrev FermatSecantParameterOpen (ξ : K) := Localization.Away (fermatAffineSecantPolynomial ξ 3)

private def fermatSecantDenominator (ξ : K) : Submonoid.powers (fermatAffineSecantPolynomial ξ 3) :=
  ⟨fermatAffineSecantPolynomial ξ 3, ⟨1, pow_one _⟩⟩

/-- Dividing by the last homogeneous coordinate is regular on the parameter open. -/
def fermatSecantParameterCoordinate (ξ : K) (i : Fin 3) : FermatSecantParameterOpen ξ :=
  IsLocalization.mk' _ (fermatAffineSecantPolynomial ξ i.castSucc) (fermatSecantDenominator ξ)

/-- Evaluate parameters over any extension field at a point of the principal open. -/
def fermatSecantEvaluation {B : Type*} [Field B] [Algebra K B]
    (ξ : K) (x : Fin 2 → B)
    (hx : fermatAffineSecant (algebraMap K B ξ) (x 0) (x 1) 3 ≠ 0) :
    FermatSecantParameterOpen ξ →ₐ[K] B :=
  IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval x) (fermatAffineSecantPolynomial ξ 3)
    (isUnit_iff_ne_zero.mpr (by rwa [fermatAffineSecantPolynomial_aeval]))

@[simp]
theorem fermatSecantEvaluation_coordinate {B : Type*} [Field B] [Algebra K B]
    (ξ : K) (x : Fin 2 → B)
    (hx : fermatAffineSecant (algebraMap K B ξ) (x 0) (x 1) 3 ≠ 0) (i : Fin 3) :
    fermatSecantEvaluation ξ x hx (fermatSecantParameterCoordinate ξ i) =
      fermatAffineSecant (algebraMap K B ξ) (x 0) (x 1) i.castSucc /
        fermatAffineSecant (algebraMap K B ξ) (x 0) (x 1) 3 := by
  let T := FermatSecantParameterOpen ξ
  let f := fermatSecantEvaluation ξ x hx
  have hUnit : IsUnit ((MvPolynomial.aeval x).toRingHom (fermatAffineSecantPolynomial ξ 3)) := by
    apply isUnit_iff_ne_zero.mpr
    change MvPolynomial.aeval x (fermatAffineSecantPolynomial ξ 3) ≠ 0
    rwa [fermatAffineSecantPolynomial_aeval]
  have hF (p : P (K := K)) : f (algebraMap (P (K := K)) T p) = MvPolynomial.aeval x p :=
    IsLocalization.Away.lift_eq (fermatAffineSecantPolynomial ξ 3) hUnit p
  have h := IsLocalization.mk'_spec T (fermatAffineSecantPolynomial ξ i.castSucc) (fermatSecantDenominator ξ)
  have h' := congrArg f h
  rw [map_mul] at h'
  change f (fermatSecantParameterCoordinate ξ i) * f (algebraMap (P (K := K)) T
    (fermatAffineSecantPolynomial ξ 3)) = f (algebraMap (P (K := K)) T
    (fermatAffineSecantPolynomial ξ i.castSucc)) at h'
  rw [hF, hF, fermatAffineSecantPolynomial_aeval, fermatAffineSecantPolynomial_aeval] at h'
  apply (eq_div_iff hx).mpr
  exact h'

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized secant formulas are regular on the principal open
where the fourth coordinate is invertible. -/
def fermatSecantAffineChartHom {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    FermatAffineChart (K := K) →ₐ[K] FermatSecantParameterOpen ξ := by
  let w := fermatAffineSecantPolynomial ξ
  let T := FermatSecantParameterOpen ξ
  let d := fermatSecantDenominator ξ
  let z := algebraMap (P (K := K)) T (w 3)
  let v := fermatSecantParameterCoordinate ξ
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
  exact fermatAffineChartHomOfPoint v hEq

@[simp]
theorem fermatSecantAffineChartHom_coordinate {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (i : Fin 3) :
    fermatSecantAffineChartHom hξ (fermatAffineChartCoordinate i) =
      fermatSecantParameterCoordinate ξ i := by
  unfold fermatSecantAffineChartHom
  exact fermatAffineChartHomOfPoint_coordinate (K := K) _ _ _

end

end Uniruledness.AbelianCover
