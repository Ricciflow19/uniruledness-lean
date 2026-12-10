import Uniruledness.AbelianCover.FermatSecantAffineMorphism
import Uniruledness.AbelianCover.SecantNormalizedInverse

/-!
# An explicit point in the domain of the inverse secant formulas
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {K A B : Type*} [Field K] [CharZero K]
variable [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The four coefficients of the decomposition use only scalar inverses
from the coefficient field and are defined over any algebra. -/
def fermatSecantComponents (ξ : K) (w : Fin 4 → A) : A × A × A × A :=
  let u := algebraMap K A (1 - ξ)⁻¹
  let c := (w 0 + w 1) * u
  let d := (w 2 + w 3) * u
  (w 0 - c, w 2 - d, c, d)

theorem fermatSecantComponents_field {B : Type*} [Field B] [CharZero B] [Algebra K B]
    (ξ : K) (w : Fin 4 → B) :
    fermatSecantComponents ξ w = fermatSecantDecomposition (algebraMap K B ξ) w := by
  simp [fermatSecantComponents, fermatSecantDecomposition, div_eq_mul_inv]

/-- Three polynomial expressions whose nonvanishing allows inversion of the secant map. -/
def fermatSecantInverseDenominators (ξ : K) (w : Fin 4 → A) : A × A × A :=
  let d := fermatSecantComponents ξ w
  (d.1, d.2.2.1, cubicSecantRight (fermatFirstLine d.1 d.2.1)
    (fermatSecondLine (algebraMap K A ξ) d.2.2.1 d.2.2.2))

theorem fermatSecantInverseDenominators_map (f : A →ₐ[K] B) (ξ : K) (w : Fin 4 → A) :
    let d := fermatSecantInverseDenominators ξ w
    fermatSecantInverseDenominators ξ (f ∘ w) = (f d.1, f d.2.1, f d.2.2) := by
  simp [fermatSecantInverseDenominators, fermatSecantComponents, cubicSecantRight,
    Fin.sum_univ_four, fermatFirstLine, fermatSecondLine]

private theorem secantRight_scaled (p q : Fin 4 → K) (a b : K) :
    cubicSecantRight (a • p) (b • q) = a * b ^ 2 * cubicSecantRight p q := by
  simp only [cubicSecantRight, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The secant with parameters one and zero gives a point with all three
inverse denominators and the fourth homogeneous coordinate nonzero. -/
theorem fermatSecant_testPoint {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    let w := fermatAffineSecant ξ 1 0
    let v (i : Fin 4) := w i / w 3
    let d := fermatSecantInverseDenominators ξ v
    w 3 ≠ 0 ∧ d.1 ≠ 0 ∧ d.2.1 ≠ 0 ∧ d.2.2 ≠ 0 := by
  let p := fermatFirstLine (1 : K) 1
  let q := fermatSecondLine ξ (1 : K) 0
  let L := cubicSecantLeft p q
  let R := cubicSecantRight p q
  let w := fermatAffineSecant ξ 1 0
  have hξ₁ : ξ ≠ 1 := fun h => (by decide : ¬ (3 : ℕ) ∣ 1)
    (hξ.dvd_of_pow_eq_one 1 (by rw [h, one_pow]))
  have hξ₂ : ξ ^ 2 ≠ 1 := fun h => (by decide : ¬ (3 : ℕ) ∣ 2) (hξ.dvd_of_pow_eq_one 2 h)
  have hR : R = 1 - ξ ^ 2 := by
    simp only [R, cubicSecantRight, Fin.sum_univ_four]
    change 1 * (1 : K) ^ 2 + (-1) * (-ξ * 1) ^ 2 + 1 * 0 ^ 2 + (-1) * (-ξ * 0) ^ 2 = _
    ring
  have hL : L = 1 - ξ := by
    simp only [L, cubicSecantLeft, Fin.sum_univ_four]
    change (1 : K) ^ 2 * 1 + (-1) ^ 2 * (-ξ * 1) + 1 ^ 2 * 0 + (-1) ^ 2 * (-ξ * 0) = _
    ring
  have hR₀ : R ≠ 0 := hR.symm ▸ sub_ne_zero.mpr (Ne.symm hξ₂)
  have hL₀ : L ≠ 0 := hL.symm ▸ sub_ne_zero.mpr (Ne.symm hξ₁)
  have h₃ : w 3 ≠ 0 := by
    change R * (-1) + (-L) * (-ξ * 0) ≠ 0
    simpa using hR₀
  let u := (w 3)⁻¹
  have hu : u ≠ 0 := inv_ne_zero h₃
  have hv : (fun i => w i / w 3) = u • w := by
    funext i
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  have hD : fermatSecantDecomposition ξ (u • w) = (u * R, u * R, u * (-L), 0) := by
    rw [fermatSecantDecomposition_smul, fermatAffineSecant_decomposition hξ₁]
    change (u * R, u * (R * 1), u * (-L), u * (-L * 0)) = _
    simp
  have hp : fermatFirstLine (u * R) (u * R) = (u * R) • p := by
    funext i
    fin_cases i <;> simp [p, fermatFirstLine]
  have hq : fermatSecondLine ξ (u * (-L)) 0 = (u * (-L)) • q := by
    funext i
    fin_cases i <;> simp [q, fermatSecondLine] <;> ring
  have hCross : cubicSecantRight (fermatFirstLine (u * R) (u * R))
      (fermatSecondLine ξ (u * (-L)) 0) ≠ 0 := by
    rw [hp, hq, secantRight_scaled]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hR₀) (pow_ne_zero 2 (mul_ne_zero hu (neg_ne_zero.mpr hL₀)))) hR₀
  change w 3 ≠ 0 ∧ _
  refine ⟨h₃, ?_⟩
  let d := fermatSecantInverseDenominators ξ (fun i => w i / w 3)
  change d.1 ≠ 0 ∧ d.2.1 ≠ 0 ∧ d.2.2 ≠ 0
  have hd : d = (u * R, u * (-L), cubicSecantRight (fermatFirstLine (u * R) (u * R))
      (fermatSecondLine ξ (u * (-L)) 0)) := by
    dsimp only [d]
    rw [hv]
    simp only [fermatSecantInverseDenominators, fermatSecantComponents_field,
      Algebra.algebraMap_self_apply, hD]
  rw [hd]
  exact ⟨mul_ne_zero hu hR₀, mul_ne_zero hu (neg_ne_zero.mpr hL₀), hCross⟩

end

end Uniruledness.AbelianCover
