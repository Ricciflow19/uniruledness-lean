import Uniruledness.AbelianCover.LogCotangentEquationUnits

/-!
# Clearing branch denominators in rational differential relations
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable {A}

/-- The product of all equations other than the specified one. -/
def otherBranchProduct (s : ι → A) (i : ι) : A := ∏ j ∈ Finset.univ.erase i, s j

theorem branchEquationProduct_factor (s : ι → A) (i : ι) :
    (∏ j, s j) = otherBranchProduct s i * s i :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

theorem branchEquation_dvd_otherProduct (s : ι → A) {i j : ι} (hij : i ≠ j) :
    s i ∣ otherBranchProduct s j :=
  Finset.dvd_prod_of_mem s (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)

end

/-- Multiplication by the full product cancels the logarithmic
denominator of the chosen differential. -/
theorem equationDLog_mul_product (s : ι → A) (i : ι) (hs : s i ≠ 0) :
    (∏ j, s j) • equationDLog K A L (s i) =
      otherBranchProduct s i • KaehlerDifferential.map K K A L (D K A (s i)) := by
  have h : algebraMap A L (s i) ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective A L).ne hs
  calc
    _ = algebraMap A L (∏ j, s j) • equationDLog K A L (s i) :=
      (IsScalarTower.algebraMap_smul L _ _).symm
    _ = algebraMap A L (otherBranchProduct s i) • D K L (algebraMap A L (s i)) := by
      rw [equationDLog, branchEquationProduct_factor, map_mul, smul_smul, mul_assoc, mul_inv_cancel₀ h, mul_one]
    _ = _ := by rw [map_D, IsScalarTower.algebraMap_smul L]

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A relation in the rational cotangent module clears to a relation of
regular differentials, with the factor of each branch omitted in its own term. -/
theorem clearEquationDLogRelation (s : ι → A) (hs : ∀ i, s i ≠ 0)
    (hInj : Function.Injective (KaehlerDifferential.map K K A L)) (x : Ω[A⁄K]) (c : ι → A)
    (h : KaehlerDifferential.map K K A L x + ∑ i, c i • equationDLog K A L (s i) = 0) :
    (∏ j, s j) • x + ∑ i, (c i * otherBranchProduct s i) • D K A (s i) = 0 := by
  let q := ∏ j, s j
  let f := KaehlerDifferential.map K K A L
  have hClear (i : ι) : q • (c i • equationDLog K A L (s i)) =
      f ((c i * otherBranchProduct s i) • D K A (s i)) := by
    calc
      _ = c i • (q • equationDLog K A L (s i)) := smul_comm _ _ _
      _ = _ := by rw [equationDLog_mul_product K A L s i (hs i), smul_smul, map_smul]
  apply hInj
  change f (q • x + ∑ i, (c i * otherBranchProduct s i) • D K A (s i)) = f 0
  calc
    _ = q • (f x + ∑ i, c i • equationDLog K A L (s i)) := by
      rw [map_add, map_sum, map_smul, smul_add, Finset.smul_sum]
      simp only [hClear]
    _ = f 0 := by rw [h, smul_zero, map_zero]

end

end Uniruledness.AbelianCover
