import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.Module
import Uniruledness.AbelianCover.AffineFermatCurve

/-!
# The nowhere-vanishing differential on an affine Fermat chart
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential MvPolynomial

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

private abbrev P := MvPolynomial (Fin 2) K
private abbrev S := AffineFermatRing K (Fin 2)
private abbrev q : P K →ₐ[K] S K := Ideal.Quotient.mkₐ K _
private abbrev x := q K (X 0)
private abbrev y := q K (X 1)

private theorem fermatAffine_relation : x K ^ 3 + y K ^ 3 = -1 := by
  have h : q K (affineFermatEquation K (Fin 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : 1 + (x K ^ 3 + y K ^ 3) = 0 := by
    simpa only [affineFermatEquation, Fin.sum_univ_two, map_add, map_one, map_pow] using h
  calc
    _ = (1 + (x K ^ 3 + y K ^ 3)) - 1 := by ring
    _ = -1 := by rw [he, zero_sub]

private def polynomialFermatDerivation : Derivation K (P K) (P K) :=
  MvPolynomial.mkDerivation K ![-(X 1)^2, (X 0)^2]

private theorem polynomialFermatDerivation_equation :
    polynomialFermatDerivation K (affineFermatEquation K (Fin 2)) = 0 := by
  simp only [affineFermatEquation, Fin.sum_univ_two, map_add, Derivation.map_one_eq_zero,
    zero_add, Derivation.leibniz_pow, polynomialFermatDerivation, MvPolynomial.mkDerivation_X,
    Nat.reduceSub, smul_eq_mul, nsmul_eq_mul]
  simp <;> ring

private theorem polynomialFermatDerivation_preserves_ideal (a : P K) (ha : q K a = 0) :
    q K (polynomialFermatDerivation K a) = 0 := by
  have hm : a ∈ Ideal.span {affineFermatEquation K (Fin 2)} := Ideal.Quotient.eq_zero_iff_mem.mp ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hm
  rw [Derivation.leibniz, polynomialFermatDerivation_equation, smul_zero, add_zero, smul_eq_mul,
    map_mul]
  have hf : q K (affineFermatEquation K (Fin 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hf, zero_mul]

private def affineFermatDerivation : Derivation K (S K) (S K) :=
  Derivation.liftOfSurjective (f := q K) (Ideal.Quotient.mkₐ_surjective K _)
    (d := polynomialFermatDerivation K) (polynomialFermatDerivation_preserves_ideal K)

@[simp]
private theorem affineFermatDerivation_x : affineFermatDerivation K (x K) = -(y K)^2 := by
  rw [affineFermatDerivation, Derivation.liftOfSurjective_apply]
  simp [polynomialFermatDerivation]

@[simp]
private theorem affineFermatDerivation_y : affineFermatDerivation K (y K) = (x K)^2 := by
  rw [affineFermatDerivation, Derivation.liftOfSurjective_apply]
  simp [polynomialFermatDerivation]

/-- The Fermat regular differential `y dx - x dy` on the standard affine chart. -/
def affineFermatDifferential : Ω[S K⁄K] :=
  y K • D K (S K) (x K) - x K • D K (S K) (y K)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Fermat differential freely generates the actual Kähler differential
module of the whole affine chart, including points on its coordinate axes. -/
def affineFermatCotangentEquiv : S K ≃ₗ[S K] Ω[S K⁄K] := by
  let x₀ := x K
  let y₀ := y K
  let D₀ := D K (S K)
  let η := affineFermatDifferential K
  let δ := affineFermatDerivation K
  let L := δ.liftKaehlerDifferential
  let C := (LinearMap.id : S K →ₗ[S K] S K).smulRight η
  have hSum : x₀ ^ 3 + y₀ ^ 3 = -1 := fermatAffine_relation K
  have hη : L η = 1 := by
    change L (y₀ • D₀ x₀ - x₀ • D₀ y₀) = _
    rw [map_sub, map_smul, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    change y₀ * δ x₀ - x₀ * δ y₀ = _
    rw [show δ x₀ = -y₀ ^ 2 from affineFermatDerivation_x K,
      show δ y₀ = x₀ ^ 2 from affineFermatDerivation_y K]
    calc
      _ = -(x₀ ^ 3 + y₀ ^ 3) := by ring
      _ = 1 := by rw [hSum, neg_neg]
  have hRel : x₀ ^ 2 • D₀ x₀ + y₀ ^ 2 • D₀ y₀ = 0 := by
    have hr := congrArg D₀ hSum
    have h3 : (3 : S K) • (x₀ ^ 2 • D₀ x₀ + y₀ ^ 2 • D₀ y₀) = 0 := by
      rw [show (3 : S K) • (x₀ ^ 2 • D₀ x₀ + y₀ ^ 2 • D₀ y₀) =
        (3 : ℕ) • (x₀ ^ 2 • D₀ x₀ + y₀ ^ 2 • D₀ y₀) from Nat.cast_smul_eq_nsmul (S K) _ _, smul_add]
      simpa only [map_add, map_neg, Derivation.map_one_eq_zero, neg_zero, Derivation.leibniz_pow,
        Nat.reduceSub] using hr
    have hUnit : IsUnit (3 : S K) := by
      have h := (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map (algebraMap K (S K))
      rwa [show algebraMap K (S K) (3 : K) = 3 from map_natCast (algebraMap K (S K)) 3] at h
    obtain ⟨u, hu⟩ := hUnit
    have h := congrArg (fun a : Ω[S K⁄K] => (↑u⁻¹ : S K) • a) h3
    rw [← hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_zero] at h
    exact h
  have hX : (-(y₀ ^ 2)) • η = D₀ x₀ := by
    change (-(y₀ ^ 2)) • (y₀ • D₀ x₀ - x₀ • D₀ y₀) = _
    calc
      _ = (-(x₀ ^ 3 + y₀ ^ 3) : S K) • D₀ x₀ +
          x₀ • (x₀ ^ 2 • D₀ x₀ + y₀ ^ 2 • D₀ y₀) := by module
      _ = _ := by rw [hRel, hSum, neg_neg, one_smul, smul_zero, add_zero]
  have hY : x₀ ^ 2 • η = D₀ y₀ := by
    change x₀ ^ 2 • (y₀ • D₀ x₀ - x₀ • D₀ y₀) = _
    calc
      _ = (-(x₀ ^ 3 + y₀ ^ 3) : S K) • D₀ y₀ +
          y₀ • (x₀ ^ 2 • D₀ x₀ + y₀ ^ 2 • D₀ y₀) := by module
      _ = _ := by rw [hRel, hSum, neg_neg, one_smul, smul_zero, add_zero]
  have hC : C.comp L = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    let left := (C.comp L).compDer D₀
    let right := (LinearMap.id : Ω[S K⁄K] →ₗ[S K] Ω[S K⁄K]).compDer D₀
    have hPoly : left.compAlgebraMap (P K) = right.compAlgebraMap (P K) := by
      apply MvPolynomial.derivation_ext
      intro j
      fin_cases j
      · change L (D₀ x₀) • η = D₀ x₀
        rw [Derivation.liftKaehlerDifferential_comp_D, show δ x₀ = -y₀ ^ 2 from affineFermatDerivation_x K]
        exact hX
      · change L (D₀ y₀) • η = D₀ y₀
        rw [Derivation.liftKaehlerDifferential_comp_D, show δ y₀ = x₀ ^ 2 from affineFermatDerivation_y K]
        exact hY
    apply Derivation.ext
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span {affineFermatEquation K (Fin 2)}) a
    exact DFunLike.congr_fun hPoly b
  refine { __ := C, invFun := L, left_inv := ?_, right_inv := ?_ }
  · intro a
    change L (a • η) = a
    rw [map_smul, hη, smul_eq_mul, mul_one]
  · intro a
    exact LinearMap.congr_fun hC a

end

end Uniruledness.AbelianCover
