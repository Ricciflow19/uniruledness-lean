import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Uniruledness.AppendixA.ChowPresentation

/-!
# Monomial reduction in the integral fan presentation

The standard monomials are ordered as `1, P, Q, H, P², PH, H², P²H`.
Multiplication by a generator preserves their integral span.
-/

namespace Uniruledness.AppendixA

open scoped BigOperators

section Relations

variable {A : Type*} [CommRing A] {p q h : A}

theorem ReducedChowRelations.ppq (r : ReducedChowRelations p q h) :
    p * p * q = p * p * h := by
  linear_combination p * r.pq

theorem ReducedChowRelations.pqq (r : ReducedChowRelations p q h) :
    p * q * q = 2 * (p * p * h) := by
  linear_combination p * r.qq

theorem ReducedChowRelations.pqh (r : ReducedChowRelations p q h) :
    p * q * h = 2 * (p * p * h) := by
  linear_combination p * r.qh

theorem ReducedChowRelations.phh (r : ReducedChowRelations p q h) :
    p * h * h = 2 * (p * p * h) :=
  chow_phh_of_quadratic r.pq r.qh

theorem ReducedChowRelations.qqq (r : ReducedChowRelations p q h) :
    q * q * q = 4 * (p * p * h) := by
  linear_combination q * r.qq + 2 * r.pqh

theorem ReducedChowRelations.qqh (r : ReducedChowRelations p q h) :
    q * q * h = 4 * (p * p * h) := by
  linear_combination h * r.qq + 2 * r.phh

theorem ReducedChowRelations.qhh (r : ReducedChowRelations p q h) :
    q * h * h = 4 * (p * p * h) := by
  linear_combination h * r.qh + 2 * r.phh

theorem ReducedChowRelations.mul_top (r : ReducedChowRelations p q h) (g : Fin 3) :
    ![p, q, h] g * (p * p * h) = 0 := by
  fin_cases g
  · change p * (p * p * h) = 0
    linear_combination h * r.ppp
  · change q * (p * p * h) = 0
    linear_combination p * r.pqh + 2 * h * r.ppp
  · change h * (p * p * h) = 0
    linear_combination p * r.phh + 2 * h * r.ppp

end Relations

/-- The eight standard monomials, in increasing degree. -/
def chowMonomial {A : Type*} [CommRing A] (p q h : A) : Fin 8 → A :=
  ![1, p, q, h, p * p, p * h, h * h, p * p * h]

def coordinateVector (j : Fin 8) (n : ℤ) : Fin 8 → ℤ :=
  fun i => if i = j then n else 0

/-- The columns give the reduction of a standard monomial times a generator. -/
def chowMultiplication (g : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  let e := coordinateVector
  fun i j =>
    (![![e 1 1, e 4 1, e 5 1, e 5 1, 0, e 7 1, e 7 2, 0],
       ![e 2 1, e 5 1, e 5 2, e 5 2, e 7 1, e 7 2, e 7 4, 0],
       ![e 3 1, e 5 1, e 5 2, e 6 1, e 7 1, e 7 2, e 7 3, 0]] g j) i

theorem chowMultiplication_monomial {A : Type*} [CommRing A] {p q h : A}
    (r : ReducedChowRelations p q h) (g : Fin 3) (j : Fin 8) :
    ![p, q, h] g * chowMonomial p q h j =
      ∑ i, chowMultiplication g i j • chowMonomial p q h i := by
  have hp := r.mul_top 0
  have hq := r.mul_top 1
  have hh := r.mul_top 2
  change p * (p * p * h) = 0 at hp
  change q * (p * p * h) = 0 at hq
  change h * (p * p * h) = 0 at hh
  fin_cases g <;> fin_cases j <;>
    simp [chowMultiplication, chowMonomial, coordinateVector, zsmul_eq_mul] <;>
    first
    | exact hp
    | exact hq
    | exact hh
    | linear_combination r.pq
    | linear_combination r.qh
    | linear_combination r.qq
    | linear_combination r.ppp
    | linear_combination r.ppq
    | linear_combination r.pqh
    | linear_combination r.phh
    | linear_combination r.qhh
    | linear_combination r.hhh
    | ring

noncomputable def chowBasisElement : Fin 8 → FanChowRing :=
  chowMonomial (chowGenerator 0) (chowGenerator 1) (chowGenerator 2)

/-- Send eight integer coordinates to the corresponding combination in the fan quotient. -/
noncomputable def chowCombination : (Fin 8 → ℤ) →+ FanChowRing where
  toFun c := ∑ i, c i • chowBasisElement i
  map_zero' := by simp
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]

@[simp] theorem chowCombination_coordinateVector (j : Fin 8) (n : ℤ) :
    chowCombination (coordinateVector j n) = n • chowBasisElement j := by
  classical
  simp [chowCombination, coordinateVector]

theorem chowGenerator_mul_basisElement (g : Fin 3) (j : Fin 8) :
    chowGenerator g * chowBasisElement j =
      chowCombination fun i => chowMultiplication g i j := by
  have h := chowMultiplication_monomial chowGenerator_relations.reduced g j
  have hg : ![chowGenerator 0, chowGenerator 1, chowGenerator 2] g = chowGenerator g := by
    fin_cases g <;> rfl
  rwa [hg] at h

theorem chowCombination_surjective : Function.Surjective chowCombination := by
  intro x
  obtain ⟨f, rfl⟩ := (Ideal.Quotient.mk_surjective (I := fanChowIdeal)) x
  induction f using MvPolynomial.induction_on with
  | C n =>
    refine ⟨coordinateVector 0 n, ?_⟩
    have hn : MvPolynomial.C n = (n : ChowPolynomial) :=
      map_intCast (MvPolynomial.C : ℤ →+* ChowPolynomial) n
    rw [chowCombination_coordinateVector, hn, map_intCast]
    change n • (1 : FanChowRing) = _
    simp [zsmul_eq_mul]
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩
  | mul_X f g hf =>
    obtain ⟨c, hc⟩ := hf
    let d : Fin 8 → ℤ := ∑ j, c j • (fun i => chowMultiplication g i j)
    refine ⟨d, ?_⟩
    rw [map_mul, ← hc, mul_comm]
    change chowCombination d = chowGenerator g * (∑ j, c j • chowBasisElement j)
    simp only [d, map_sum, map_zsmul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← chowGenerator_mul_basisElement, zsmul_eq_mul, zsmul_eq_mul]
    ring

end Uniruledness.AppendixA
