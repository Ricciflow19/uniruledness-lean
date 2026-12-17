import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Uniruledness.AbelianCover.BranchData

/-!
# Cube independence of ratios of distinct prime branch equations
-/

namespace Uniruledness.AbelianCover

variable {R K : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
  [Field K] [Algebra R K] [IsFractionRing R K]

def primeBranchRatio (s : Fin 4 → R) (i : Fin 3) : K :=
  algebraMap R K (s i.castSucc) / algebraMap R K (s 3)

set_option maxHeartbeats 1000000 in
/-- Clearing denominators in a cube relation and taking multiplicities of
the three numerator primes forces each exponent to be divisible by three. -/
theorem primeBranchRatios_cube_independent (s : Fin 4 → R) (hs : ∀ i, Prime (s i))
    (hDist : ∀ i j, i ≠ j → ¬s i ∣ s j)
    (a : CoverCharacter) (w : K)
    (hCube : w ^ 3 = ∏ i, primeBranchRatio (K := K) s i ^ (a i).val) : a = 0 := by
  classical
  let f := algebraMap R K
  have hInjective : Function.Injective f := IsFractionRing.injective R K
  have hMapZero {r : R} (hr : r ≠ 0) : f r ≠ 0 := by simpa [f] using hInjective.ne hr
  let N := ∏ i : Fin 3, s i.castSucc ^ (a i).val
  let D := s 3 ^ ∑ i : Fin 3, (a i).val
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hs i.castSucc).ne_zero)
  have hD : D ≠ 0 := pow_ne_zero _ (hs 3).ne_zero
  have hh : w ^ 3 = f N / f D := by
    simpa [primeBranchRatio, f, N, D, div_pow, Finset.prod_div_distrib, map_prod,
      Finset.prod_pow_eq_pow_sum] using hCube
  have hw : w ≠ 0 := by
    intro h
    exact (div_ne_zero (hMapZero hN) (hMapZero hD)) (hh.symm.trans (by simp [h]))
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective R w
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    intro hp
    exact hw (by simp [hp])
  have hEq : p ^ 3 * D = N * q ^ 3 := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 3 (hMapZero hq0)) (hMapZero hD)] at hh
    apply hInjective
    simpa only [map_mul, map_pow, f] using hh
  funext j
  let r := s j.castSucc
  have hr : Prime r := hs j.castSucc
  have hmN : emultiplicity r N = (a j).val := by
    change emultiplicity r (∏ i : Fin 3, s i.castSucc ^ (a i).val) = _
    rw [Finset.emultiplicity_prod hr, Finset.sum_eq_single j]
    · exact emultiplicity_pow_self_of_prime hr _
    · intro i _ hi
      rw [emultiplicity_pow hr, emultiplicity_eq_zero.mpr
        (hDist j.castSucc i.castSucc (fun he => hi (Fin.castSucc_injective 3 he).symm)), mul_zero]
    · simp
  have hmD : emultiplicity r D = 0 := by
    change emultiplicity r (s 3 ^ ∑ i : Fin 3, (a i).val) = 0
    rw [emultiplicity_pow hr, emultiplicity_eq_zero.mpr
      (hDist j.castSucc 3 (Fin.castSucc_ne_last j)), mul_zero]
  have hpFinite := FiniteMultiplicity.of_not_isUnit hr.not_isUnit hp0
  have hqFinite := FiniteMultiplicity.of_not_isUnit hr.not_isUnit hq0
  have hm := congrArg (emultiplicity r) hEq
  rw [emultiplicity_mul hr, emultiplicity_mul hr, hmN, hmD, add_zero,
    emultiplicity_pow hr, emultiplicity_pow hr, hpFinite.emultiplicity_eq_multiplicity,
    hqFinite.emultiplicity_eq_multiplicity] at hm
  have hm' : 3 * multiplicity r p = (a j).val + 3 * multiplicity r q := by exact_mod_cast hm
  have hlt := ZMod.val_lt (a j)
  apply ZMod.val_injective
  change (a j).val = 0
  omega

end Uniruledness.AbelianCover
