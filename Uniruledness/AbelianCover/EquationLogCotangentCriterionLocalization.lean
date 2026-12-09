import Mathlib.RingTheory.Localization.Integer
import Uniruledness.AbelianCover.EquationLogCotangentResidues
import Uniruledness.AbelianCover.LogCotangentLocalization

/-!
# The residue coefficient criterion is preserved by localization
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable (K A B L : Type u) [CommRing K] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B] [Algebra A L] [Algebra B L]
variable [IsScalarTower K A B] [IsScalarTower K A L] [IsScalarTower K B L] [IsScalarTower A B L]
variable [IsFractionRing A L] [IsFractionRing B L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → A)

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A relation over a localization clears to a relation on the
original affine ring. The resulting divisibility descends because the
common denominator is a unit in the localization. -/
theorem equationLogCoefficientCriterion_localization (M : Submonoid A) [IsLocalization M B]
    (hA : EquationLogCoefficientCriterion K A L s) :
    EquationLogCoefficientCriterion K B L (algebraMap A B ∘ s) := by
  let f := KaehlerDifferential.map K K A B
  let g := KaehlerDifferential.map K K B L
  letI : IsLocalizedModule M f := KaehlerDifferential.isLocalizedModule_map K A B M
  intro x c h i
  obtain ⟨⟨y, e⟩, hy⟩ := IsLocalizedModule.surj M f x
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M c
  choose a ha using hd
  let q := algebraMap A B (d : A) * algebraMap A B (e : A)
  let n (j : ι) := (e : A) * a j
  have hX : KaehlerDifferential.map K K A L ((d : A) • y) = q • g x := by
    have hy' : f y = algebraMap A B (e : A) • x := hy.symm.trans
      (IsScalarTower.algebraMap_smul B (e : A) x).symm
    rw [← kaehlerDifferential_map_tower K A B L, map_smul, ← IsScalarTower.algebraMap_smul B (d : A) (f y),
      map_smul, hy', map_smul, smul_smul]
  have hN (j : ι) : algebraMap A B (n j) = q * c j := by
    have hAj : algebraMap A B (a j) = algebraMap A B (d : A) * c j := by
      simpa only [Algebra.smul_def] using ha j
    change algebraMap A B ((e : A) * a j) = q * c j
    rw [map_mul, hAj, ← mul_assoc, mul_comm (algebraMap A B (e : A))]
  have hRel :
      KaehlerDifferential.map K K A L ((d : A) • y) +
        ∑ j, n j • equationDLog K A L (s j) = 0 := by
    calc
      _ = q • (g x + ∑ j, c j • equationDLog K B L ((algebraMap A B ∘ s) j)) := by
        rw [hX, smul_add, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        change n j • equationDLog K A L (s j) = q • (c j • equationDLog K B L (algebraMap A B (s j)))
        rw [← IsScalarTower.algebraMap_smul B (n j) (equationDLog K A L (s j)), hN,
          equationDLog_algebraMap K A B L, smul_smul]
      _ = 0 := by rw [h, smul_zero]
  have hDiv := map_dvd (algebraMap A B) (hA ((d : A) • y) n hRel i)
  rw [hN i] at hDiv
  have hq : IsUnit q := (IsLocalization.map_units B d).mul (IsLocalization.map_units B e)
  exact hq.dvd_mul_left.mp hDiv

end

section

variable {K B L : Type u} [CommRing K] [CommRing B] [IsDomain B] [Field L]
variable [Algebra K B] [Algebra K L] [Algebra B L] [IsScalarTower K B L] [IsFractionRing B L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replacing each equation by a unit multiple preserves the residue
coefficient criterion because the unit logarithmic terms are regular. -/
theorem equationLogCoefficientCriterion_units (s : ι → B) (hs : ∀ i, s i ≠ 0)
    (v : ι → Bˣ) (hB : EquationLogCoefficientCriterion K B L s) :
    EquationLogCoefficientCriterion K B L (fun i => (v i : B) * s i) := by
  intro x c h i
  choose y hy using fun j => equationDLog_unit_mem_regular K B L (v j)
  have hRel :
      KaehlerDifferential.map K K B L (x + ∑ j, c j • y j) + ∑ j, c j • equationDLog K B L (s j) = 0 := by
    calc
      _ = KaehlerDifferential.map K K B L x +
          ∑ j, c j • equationDLog K B L ((v j : B) * s j) := by
        simp only [map_add, map_sum, map_smul, hy, equationDLog_mul K B L _ _ (Units.ne_zero _) (hs _),
          smul_add, Finset.sum_add_distrib, add_assoc]
      _ = 0 := h
  obtain ⟨q, hq⟩ := hB (x + ∑ j, c j • y j) c hRel i
  refine ⟨(↑(v i)⁻¹ : B) * q, ?_⟩
  rw [hq]
  change s i * q = ((v i : B) * s i) * ((↑(v i)⁻¹ : B) * q)
  rw [mul_comm (v i : B) (s i), mul_assoc, ← mul_assoc (v i : B), Units.mul_inv, one_mul]

end

end Uniruledness.AbelianCover
