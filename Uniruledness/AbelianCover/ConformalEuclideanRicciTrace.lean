import Uniruledness.AbelianCover.ConformalEuclideanChristoffel

/-!
# Contraction of the Ricci tensor of a conformal connection
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coordinate derivative of the conformal connection, written
in terms of the second coordinate derivatives of the potential. -/
def conformalEuclideanConnectionDerivative (Q : I → I → ℝ) (l k i j : I) : ℝ :=
  conformalEuclideanConnection (Q l) k i j

private theorem conformalConnection_derivative_trace (Q : I → I → ℝ) (i : I) :
    (∑ k, (conformalEuclideanConnectionDerivative Q k k i i -
      conformalEuclideanConnectionDerivative Q i k i k)) =
      (2 - (Fintype.card I : ℝ)) * Q i i - ∑ k, Q k k := by
  have h (k : I) : conformalEuclideanConnectionDerivative Q k k i i -
      conformalEuclideanConnectionDerivative Q i k i k =
      (if k = i then 2 * Q i i else 0) - (Q k k + Q i i) := by
    by_cases hk : k = i
    · subst k
      simp [conformalEuclideanConnectionDerivative, conformalEuclideanConnection]
      ring
    · simp [conformalEuclideanConnectionDerivative, conformalEuclideanConnection, hk, Ne.symm hk]
      ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp
  ring

omit [Fintype I] in
private theorem conformalConnection_trace_entry (p : I → ℝ) (l k : I) :
    conformalEuclideanConnection p k k l = p l := by
  simp [conformalEuclideanConnection]

private theorem conformalConnection_first_product_sum (p : I → ℝ) (i : I) :
    (∑ k, ∑ l, conformalEuclideanConnection p k k l * conformalEuclideanConnection p l i i) =
      (Fintype.card I : ℝ) * (2 * (p i)^2 - ∑ l, (p l)^2) := by
  simp_rw [conformalConnection_trace_entry]
  have h (l : I) :
      p l * conformalEuclideanConnection p l i i =
        (if l = i then 2 * (p i)^2 else 0) - (p l)^2 := by
    by_cases hl : l = i
    · subst l
      simp [conformalEuclideanConnection]
      ring
    · simp [conformalEuclideanConnection, hl, pow_two]
  simp [h, Finset.sum_sub_distrib]
  ring

private theorem conformalConnection_second_product_inner_sum (p : I → ℝ) (i k : I) :
    (∑ l, conformalEuclideanConnection p k i l * conformalEuclideanConnection p l i k) =
      (p i)^2 - (p k)^2 + (if k = i then 2 * (p i)^2 - ∑ l, (p l)^2 else 0) := by
  by_cases hki : k = i
  · subst k
    have h (l : I) :
        conformalEuclideanConnection p i i l * conformalEuclideanConnection p l i i =
          (if l = i then 2 * (p i)^2 else 0) - (p l)^2 := by
      rw [conformalConnection_trace_entry]
      by_cases hl : l = i
      · subst l
        simp [conformalEuclideanConnection]
        ring
      · simp [conformalEuclideanConnection, hl, pow_two]
    simp [h, Finset.sum_sub_distrib]
  · have h (l : I) :
        conformalEuclideanConnection p k i l * conformalEuclideanConnection p l i k =
          (if l = k then (p i)^2 else 0) - (if l = i then (p k)^2 else 0) := by
      by_cases hlk : l = k
      · subst l
        simp [conformalEuclideanConnection, hki, Ne.symm hki, pow_two]
      · by_cases hli : l = i
        · subst l
          simp [conformalEuclideanConnection, hki, Ne.symm hki, pow_two]
        · simp [conformalEuclideanConnection, hki, Ne.symm hki, hlk, Ne.symm hlk,
            hli, Ne.symm hli]
    simp [h, Finset.sum_sub_distrib, hki]

private theorem conformalConnection_second_product_sum (p : I → ℝ) (i : I) :
    (∑ k, ∑ l, conformalEuclideanConnection p k i l * conformalEuclideanConnection p l i k) =
      ((Fintype.card I : ℝ) + 2) * (p i)^2 - 2 * ∑ l, (p l)^2 := by
  simp_rw [conformalConnection_second_product_inner_sum p i]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

/-- The trace against the Euclidean inner product of the Ricci tensor
of a conformal connection. -/
theorem conformalEuclideanRicci_trace (p : I → ℝ) (Q : I → I → ℝ) :
    (ricciFromConnection (conformalEuclideanConnection p) (conformalEuclideanConnectionDerivative Q)).trace =
      -2 * ((Fintype.card I : ℝ) - 1) * (∑ i, Q i i) -
        ((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) - 2) * (∑ i, (p i)^2) := by
  let n : ℝ := Fintype.card I
  let S := ∑ i, (p i)^2
  let L := ∑ i, Q i i
  have hDiag (i : I) :
      ricciFromConnection (conformalEuclideanConnection p) (conformalEuclideanConnectionDerivative Q) i i =
        (2 - n) * Q i i - L + (n - 2) * ((p i)^2 - S) := by
    unfold ricciFromConnection
    rw [Finset.sum_add_distrib, conformalConnection_derivative_trace]
    simp_rw [Finset.sum_sub_distrib]
    rw [conformalConnection_first_product_sum, conformalConnection_second_product_sum]
    dsimp only [L, n, S]
    ring
  change (∑ i, ricciFromConnection (conformalEuclideanConnection p)
    (conformalEuclideanConnectionDerivative Q) i i) = _
  simp_rw [hDiag, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSub : (∑ i, ((p i)^2 - S)) = S - n * S := by
    rw [Finset.sum_sub_distrib]
    simp [S, n]
  rw [hSub]
  change (2 - n) * L - n * L + (n - 2) * (S - n * S) = -2 * (n - 1) * L - (n - 1) * (n - 2) * S
  ring

end

end Uniruledness.AbelianCover
