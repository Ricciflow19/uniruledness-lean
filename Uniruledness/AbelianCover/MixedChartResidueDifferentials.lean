import Mathlib.Tactic.Ring
import Uniruledness.AbelianCover.MixedChartRamification

/-!
# Character residue forms in the actual mixed cubic root algebra
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

def mixedChartCharacterMonomial (a : Fin 3 → A) (c : Fin 3 → Fin 3) : CubicRootAlgebra a :=
  ∏ j : Fin 3, cubicRoot a j ^ (c j : ℕ)

private def mixedCharacterAway (a : Fin 3 → A) (c : Fin 3 → Fin 3) (i : Fin 3) : CubicRootAlgebra a :=
  ∏ j ∈ Finset.univ.erase i, cubicRoot a j ^ (c j : ℕ)

private theorem mixedChartCharacterMonomial_factor (a : Fin 3 → A) (c : Fin 3 → Fin 3) (i : Fin 3) :
    mixedChartCharacterMonomial a c = mixedCharacterAway a c i * cubicRoot a i ^ (c i : ℕ) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

/-- In a ramified direction, the differential of the root contributes
one to the character, so the coefficient exponent is shifted by one. -/
def mixedChartCharacterDifferential (a r : Fin 3 → A) (J : Finset (Fin 3)) (c : Fin 3 → Fin 3) (i : Fin 3) :
    Ω[CubicRootAlgebra a⁄K] :=
  if i ∈ J then
    (mixedCharacterAway a c i * cubicRoot a i ^ (if c i = 0 then 2 else (c i : ℕ) - 1)) •
      D K (CubicRootAlgebra a) (cubicRoot a i)
  else
    mixedChartCharacterMonomial a c • D K (CubicRootAlgebra a) (algebraMap A (CubicRootAlgebra a) (r i))

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the mixed chart, the base cotangent pullback acquires a branch
equation exactly for an active direction of nonzero character residue. -/
theorem mixedChartCharacterDifferential_mul (a r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = a i) (c : Fin 3 → Fin 3) (i : Fin 3) :
    let P := CubicRootAlgebra a
    ((if i ∈ J then (3 : P) else 1) * (if i ∈ J ∧ c i ≠ 0 then algebraMap A P (r i) else 1)) •
      mixedChartCharacterDifferential (K := K) a r J c i =
      mixedChartCharacterMonomial a c • D K P (algebraMap A P (r i)) := by
  let P := CubicRootAlgebra a
  let w := cubicRoot a i
  change ((if i ∈ J then (3 : P) else 1) * (if i ∈ J ∧ c i ≠ 0 then algebraMap A P (r i) else 1)) •
      mixedChartCharacterDifferential (K := K) a r J c i =
        mixedChartCharacterMonomial a c • D K P (algebraMap A P (r i))
  by_cases hi : i ∈ J
  · have hCube : algebraMap A P (r i) = w ^ 3 := by
      rw [hr i hi, cubicRoot_cube]
    have hD : D K P (algebraMap A P (r i)) = ((3 : P) * w ^ 2) • D K P w := by
      rw [hCube, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul P, smul_smul]
      rfl
    rw [hD, mixedChartCharacterMonomial_factor a c i]
    let dw := D K P w
    have hSmul (z v : P) : z • (v • dw) = (z * v) • dw := (mul_smul z v dw).symm
    by_cases hc : c i = 0
    · have hExp : (c i : ℕ) = 0 := congrArg Fin.val hc
      simp only [mixedChartCharacterDifferential, hi, true_and, ite_true, hc, not_true_eq_false, ite_false,
        mul_one, hExp, pow_zero, hSmul]
      change (3 * (mixedCharacterAway a c i * w ^ 2)) • dw =
        (mixedCharacterAway a c i * (3 * w ^ 2)) • dw
      exact congrArg (fun z : P => z • dw) (by ring)
    · have hp : 0 < (c i : ℕ) := Nat.pos_of_ne_zero (fun hz => hc (Fin.ext hz))
      have hExp : 3 + ((c i : ℕ) - 1) = (c i : ℕ) + 2 := by omega
      have hPowers : w ^ 3 * w ^ ((c i : ℕ) - 1) = w ^ (c i : ℕ) * w ^ 2 := by
        rw [← pow_add, ← pow_add, hExp]
      simp only [mixedChartCharacterDifferential, hi, true_and, ite_true, ite_eq_right hc, hCube, hSmul]
      have hMul : (3 * w ^ 3) * (mixedCharacterAway a c i * w ^ ((c i : ℕ) - 1)) =
          (mixedCharacterAway a c i * w ^ (c i : ℕ)) * (3 * w ^ 2) := by
        calc
          _ = (3 * mixedCharacterAway a c i) * (w ^ 3 * w ^ ((c i : ℕ) - 1)) := by ring
          _ = _ := by rw [hPowers]; ring
      exact congrArg (fun z : P => z • dw) hMul
  · simp only [mixedChartCharacterDifferential, hi, false_and, ite_false, one_mul]
    exact one_smul P (mixedChartCharacterMonomial a c • D K P (algebraMap A P (r i)))

end

end Uniruledness.AbelianCover
