import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Uniruledness.AbelianCover.DiagonalResidueSequence

/-!
# Logarithmic differential frames in the fraction field of an affine chart
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct
open scoped nonZeroDivisors

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
variable {ι : Type*}

def fractionLogCoordinates (q : ι → A) : (ι → A) →ₗ[A] (ι → L) where
  toFun x i := (algebraMap A L (q i))⁻¹ * algebraMap A L (x i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add, mul_add]
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]
    ring

theorem fractionLogCoordinates_injective (q : ι → A) (hq : ∀ i, q i ≠ 0) :
    Function.Injective (fractionLogCoordinates A L q) := by
  intro x y h
  funext i
  have hu : algebraMap A L (q i) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A L).ne (hq i)
  exact IsFractionRing.injective A L (mul_left_cancel₀ (inv_ne_zero hu) (congrFun h i))

theorem fractionLogCoordinates_diagonal (q : ι → A) (hq : ∀ i, q i ≠ 0) (x : ι → A) :
    fractionLogCoordinates A L q (diagonalEquationMap q x) = fun i => algebraMap A L (x i) := by
  funext i
  change (algebraMap A L (q i))⁻¹ * algebraMap A L (q i * x i) = algebraMap A L (x i)
  have hu : algebraMap A L (q i) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A L).ne (hq i)
  rw [map_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

/-- Extend a regular cotangent basis to the differential module of the
fraction field by differential localization. -/
def fractionCotangentBasis (b : Module.Basis ι A Ω[A⁄K]) : Module.Basis ι L Ω[L⁄K] :=
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) A⁰
  (b.baseChange L).map (tensorKaehlerEquivOfFormallyEtale K A L)

theorem fractionCotangentBasis_apply (b : Module.Basis ι A Ω[A⁄K]) (i : ι) :
    fractionCotangentBasis K A L b i = KaehlerDifferential.map K K A L (b i) := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) A⁰
  unfold fractionCotangentBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, tensorKaehlerEquivOfFormallyEtale_apply,
    mapBaseChange_tmul, one_smul]

variable [Fintype ι] [DecidableEq ι]

/-- In the rational extension of a regular frame, divide its individual
basis vectors by the indicated local equations. -/
def fractionalLogCotangentFrame (b : Module.Basis ι A Ω[A⁄K]) (q : ι → A) : (ι → A) →ₗ[A] Ω[L⁄K] :=
  ((fractionCotangentBasis K A L b).equivFun.symm.toLinearMap.restrictScalars A).comp
    (fractionLogCoordinates A L q)

theorem fractionalLogCotangentFrame_injective (b : Module.Basis ι A Ω[A⁄K])
    (q : ι → A) (hq : ∀ i, q i ≠ 0) : Function.Injective (fractionalLogCotangentFrame K A L b q) :=
  (fractionCotangentBasis K A L b).equivFun.symm.injective.comp (fractionLogCoordinates_injective A L q hq)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of regular differentials in the fractional frame is
the diagonal map of multiplication by the local equations. -/
theorem fractionalLogCotangentFrame_regular (b : Module.Basis ι A Ω[A⁄K])
    (q : ι → A) (hq : ∀ i, q i ≠ 0) :
    (fractionalLogCotangentFrame K A L b q).comp ((diagonalEquationMap q).comp b.equivFun.toLinearMap) =
      KaehlerDifferential.map K K A L := by
  apply b.ext
  intro i
  let B := fractionCotangentBasis K A L b
  change B.equivFun.symm (fractionLogCoordinates A L q (diagonalEquationMap q (b.equivFun (b i)))) = _
  apply B.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, fractionLogCoordinates_diagonal A L q hq,
    ← fractionCotangentBasis_apply K A L b i]
  funext j
  change algebraMap A L (b.equivFun (b i) j) = B.equivFun (B i) j
  by_cases hij : i = j <;> simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, hij]

end

end Uniruledness.AbelianCover
