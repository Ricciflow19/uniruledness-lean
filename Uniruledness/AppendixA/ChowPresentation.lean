import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Uniruledness.AppendixA.IntersectionArithmetic

/-!
# The integral fan presentation in Appendix A

The five minimal nonfaces give equations in the three divisor generators
`P, Q, H`. We reduce these equations over an arbitrary commutative ring.
The quotient below is the fan presentation used to compute intersections.
-/

namespace Uniruledness.AppendixA

/-- The minimal-nonface relations after substituting (37). -/
structure FanChowRelations {A : Type*} [CommRing A] (p q h : A) : Prop where
  d01 : (q - 2 * p) * (q - h) = 0
  d05 : (q - 2 * p) * h = 0
  d12 : (q - h) * p = 0
  d234 : p * (p - q + h) * (p - q + h) = 0
  d345 : (p - q + h) * (p - q + h) * h = 0

/-- Triangular relations for reduction to an integral basis. -/
structure ReducedChowRelations {A : Type*} [CommRing A] (p q h : A) : Prop where
  pq : p * q = p * h
  qh : q * h = 2 * (p * h)
  qq : q * q = 2 * (p * h)
  ppp : p * p * p = 0
  hhh : h * h * h = 3 * (p * p * h)

section Relations

variable {A : Type*} [CommRing A] {p q h : A}

theorem FanChowRelations.pq (r : FanChowRelations p q h) :
    p * q = p * h := by
  linear_combination r.d12

theorem FanChowRelations.qh (r : FanChowRelations p q h) :
    q * h = 2 * (p * h) := by
  linear_combination r.d05

theorem FanChowRelations.qq (r : FanChowRelations p q h) :
    q * q = 2 * (p * h) := by
  linear_combination r.d01 + r.qh + 2 * r.pq

theorem chow_phh_of_quadratic (hpq : p * q = p * h) (hqh : q * h = 2 * (p * h)) :
    p * h * h = 2 * (p * p * h) := by
  linear_combination p * hqh - h * hpq

theorem FanChowRelations.reduced (r : FanChowRelations p q h) : ReducedChowRelations p q h := by
  have hphh := chow_phh_of_quadratic r.pq r.qh
  refine ⟨r.pq, r.qh, r.qq, ?_, ?_⟩
  · linear_combination r.d234 - p * r.qq - hphh + 2 * p * r.pq + 2 * p * r.qh
  · linear_combination r.d345 - h * r.qq + 2 * p * r.qh + 2 * h * r.qh

theorem ReducedChowRelations.fan (r : ReducedChowRelations p q h) : FanChowRelations p q h := by
  have hphh := chow_phh_of_quadratic r.pq r.qh
  constructor
  · linear_combination r.qq - r.qh - 2 * r.pq
  · linear_combination r.qh
  · linear_combination r.pq
  · linear_combination r.ppp + p * r.qq + hphh - 2 * p * r.pq - 2 * p * r.qh
  · linear_combination r.hhh + h * r.qq - 2 * p * r.qh - 2 * h * r.qh

theorem fanChowRelations_iff_reduced :
    FanChowRelations p q h ↔ ReducedChowRelations p q h :=
  ⟨FanChowRelations.reduced, ReducedChowRelations.fan⟩

end Relations

open MvPolynomial

/-- The three-variable polynomial ring of the integral fan presentation. -/
abbrev ChowPolynomial := MvPolynomial (Fin 3) ℤ

/-- The five polynomials in the presentation, in the order of (42). -/
def fanChowPolynomial {A : Type*} [CommRing A] (p q h : A) : Fin 5 → A :=
  ![(q - 2 * p) * (q - h), (q - 2 * p) * h, (q - h) * p,
    p * (p - q + h) * (p - q + h), (p - q + h) * (p - q + h) * h]

theorem fanChowRelations_iff_polynomials {A : Type*} [CommRing A] (p q h : A) :
    FanChowRelations p q h ↔ ∀ i, fanChowPolynomial p q h i = 0 := by
  constructor
  · rintro ⟨h01, h05, h12, h234, h345⟩ i
    fin_cases i <;> assumption
  · intro hr
    exact ⟨hr 0, hr 1, hr 2, hr 3, hr 4⟩

noncomputable def fanChowIdeal : Ideal ChowPolynomial :=
  Ideal.span (Set.range (fanChowPolynomial (X 0) (X 1) (X 2)))

/-- The integral Stanley–Reisner presentation after eliminating the linear relations. -/
abbrev FanChowRing := ChowPolynomial ⧸ fanChowIdeal

noncomputable def chowGenerator (i : Fin 3) : FanChowRing := Ideal.Quotient.mk fanChowIdeal (X i)

theorem map_fanChowPolynomial {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p q h : A) (i : Fin 5) :
    f (fanChowPolynomial p q h i) = fanChowPolynomial (f p) (f q) (f h) i := by
  fin_cases i <;> simp [fanChowPolynomial, map_ofNat]

theorem chowGenerator_relations :
    FanChowRelations (chowGenerator 0) (chowGenerator 1) (chowGenerator 2) := by
  rw [fanChowRelations_iff_polynomials]
  intro i
  simp only [chowGenerator, ← map_fanChowPolynomial]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- Evaluate the presentation at three elements satisfying the minimal-nonface relations. -/
noncomputable def fanChowLift {A : Type*} [CommRing A] (p q h : A)
    (r : FanChowRelations p q h) : FanChowRing →+* A :=
  Ideal.Quotient.lift fanChowIdeal (eval₂Hom (Int.castRingHom A) ![p, q, h]) (by
    have hk : fanChowIdeal ≤ RingHom.ker (eval₂Hom (Int.castRingHom A) ![p, q, h]) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change eval₂Hom (Int.castRingHom A) ![p, q, h] (fanChowPolynomial (X 0) (X 1) (X 2) i) = 0
      rw [map_fanChowPolynomial, eval₂Hom_X', eval₂Hom_X', eval₂Hom_X']
      exact (fanChowRelations_iff_polynomials p q h).mp r i
    exact fun _ hf => hk hf)

@[simp] theorem fanChowLift_generator {A : Type*} [CommRing A] (p q h : A)
    (r : FanChowRelations p q h) (i : Fin 3) :
    fanChowLift p q h r (chowGenerator i) = ![p, q, h] i := by
  exact eval₂Hom_X' (Int.castRingHom A) ![p, q, h] i

theorem fanChowHom_ext {A : Type*} [CommRing A] {f g : FanChowRing →+* A}
    (h : ∀ i, f (chowGenerator i) = g (chowGenerator i)) : f = g := by
  have hc : f.comp (Ideal.Quotient.mk fanChowIdeal) = g.comp (Ideal.Quotient.mk fanChowIdeal) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      have hn : C n = (n : ChowPolynomial) := map_intCast (C : ℤ →+* ChowPolynomial) n
      rw [hn]
      simp
    · exact h
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective (I := fanChowIdeal)) x
  exact DFunLike.congr_fun hc p

end Uniruledness.AppendixA
