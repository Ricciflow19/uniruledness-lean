import Mathlib.RingTheory.Coprime.Lemmas
import Uniruledness.AbelianCover.LogCotangentDenominatorClearing

/-!
# Divisibility of coefficients in logarithmic differential relations
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private theorem dvd_of_gradient_span_top {s c : A} (g : κ → A)
    (hTop : Ideal.span (insert s (Set.range g)) = ⊤)
    (hGrad : ∀ j, s ∣ c * g j) : s ∣ c := by
  let I : Ideal A := Ideal.span {s}
  let J : Ideal A := Submodule.comap (LinearMap.mulLeft A c) I
  have hJ : Ideal.span (insert s (Set.range g)) ≤ J := by
    apply Ideal.span_le.mpr
    intro y hy
    change c * y ∈ I
    rcases Set.mem_insert_iff.mp hy with he | ⟨j, rfl⟩
    · rw [he]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_left s c)
    · exact Ideal.mem_span_singleton.mpr (hGrad j)
  have hOne : (1 : A) ∈ J := hJ (by rw [hTop]; trivial)
  change c * 1 ∈ I at hOne
  exact Ideal.mem_span_singleton.mp (by simpa only [mul_one] using hOne)

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Regular differentials can cancel a sum of logarithmic generators only
when each coefficient is divisible by its own branch equation. -/
theorem equationDLogRelation_coefficient_dvd [DecompositionMonoid A] (b : Module.Basis κ A Ω[A⁄K])
    (s : ι → A) (hs : ∀ i, s i ≠ 0) (hPair : Pairwise (fun i j => IsRelPrime (s i) (s j)))
    (hGrad : ∀ i, Ideal.span (insert (s i) (Set.range fun j => b.repr (D K A (s i)) j)) = ⊤)
    (hInj : Function.Injective (KaehlerDifferential.map K K A L)) (x : Ω[A⁄K]) (c : ι → A)
    (h : KaehlerDifferential.map K K A L x + ∑ i, c i • equationDLog K A L (s i) = 0)
    (i : ι) : s i ∣ c i := by
  have hCleared := clearEquationDLogRelation K A L s hs hInj x c h
  let I : Ideal A := Ideal.span {s i}
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hKill {a : A} (ha : s i ∣ a) : q a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)
  have hProd : q (∏ j, s j) = 0 := hKill (Finset.dvd_prod_of_mem s (Finset.mem_univ i))
  have hRel : IsRelPrime (s i) (otherBranchProduct s i) := by
    exact IsRelPrime.prod_right fun j hj => hPair (Ne.symm (Finset.mem_erase.mp hj).1)
  refine hRel.dvd_of_dvd_mul_right (dvd_of_gradient_span_top A _ (hGrad i) fun j => ?_)
  let l : Ω[A⁄K] →ₗ[A] A := (Finsupp.lapply j).comp b.repr.toLinearMap
  have hCoord := congrArg (fun y => q (l y)) hCleared
  simp only [map_add, map_sum, map_smul, smul_eq_mul, map_mul, hProd, zero_mul, zero_add, map_zero] at hCoord
  have hSingle :
      (∑ k, q (c k) * q (otherBranchProduct s k) * q (l (D K A (s k)))) =
        q (c i) * q (otherBranchProduct s i) * q (l (D K A (s i))) := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      rw [hKill (branchEquation_dvd_otherProduct s hki.symm), mul_zero, zero_mul]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hSingle] at hCoord
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q ((c i * otherBranchProduct s i) * l (D K A (s i))) = 0
  simpa only [map_mul] using hCoord

end

end Uniruledness.AbelianCover
