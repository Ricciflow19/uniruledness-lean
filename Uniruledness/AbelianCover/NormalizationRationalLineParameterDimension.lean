import Uniruledness.AbelianCover.NormalizationRationalLineNonconstant

/-!
# Transcendence degree of the rational-line parameters
-/

namespace Uniruledness.AbelianCover

open Algebra Cardinal AlgebraicGeometry Uniruledness.AppendixA

noncomputable section

universe u

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial line over a subalgebra of a field of transcendence
degree two needs a parameter algebra of transcendence degree two if
its principal open dominates a chart with three independent coordinates. -/
theorem rationalLine_parameter_trdeg_eq_two
    {K E : Type u} [Field K] [Field E] [Algebra K E] (hE : trdeg K E = 2)
    (A : Subalgebra K E) {d : Polynomial A} (hd : d ≠ 0)
    (g : MvPolynomial (Fin 3) K →ₐ[K] Localization.Away d) (hg : Function.Injective g) :
    trdeg K A = 2 := by
  let T := Localization.Away d
  letI aT : Algebra (Polynomial A) T := inferInstanceAs
    (Algebra (Polynomial A) (Localization (Submonoid.powers d)))
  letI : SMul (Polynomial A) T := aT.toSMul
  letI : IsDomain T := IsLocalization.Away.isDomain T hd
  letI : Algebra.IsAlgebraic (Polynomial A) T :=
    IsLocalization.isAlgebraic T (Submonoid.powers d)
  letI : FaithfulSMul (Polynomial A) (Localization.Away d) :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial A) (Localization.Away d)).mpr
      (IsLocalization.injective (Localization.Away d) (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  letI : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K A).injective
  letI : FaithfulSMul A (Polynomial A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Polynomial.C_injective
  letI : FaithfulSMul K (Polynomial A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K (Polynomial A)).injective
  have hT := trdeg_add_eq K (Polynomial A) (A := Localization.Away d)
  have hZero : trdeg (Polynomial A) (Localization.Away d) = 0 := trdeg_eq_zero
  rw [hZero, add_zero] at hT
  have hP := trdeg_add_eq K A (A := Polynomial A)
  rw [Polynomial.trdeg_of_isDomain, hT] at hP
  have hThree : (3 : Cardinal.{u}) ≤ trdeg K T := by
    have h : ((3 : ℕ) : Cardinal.{u}) ≤ trdeg K T := by
      simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]
        using trdeg_le_of_injective g hg
    exact (by norm_num : (3 : Cardinal.{u}) = ((3 : ℕ) : Cardinal.{u})).trans_le h
  have hLow : (2 : Cardinal.{u}) ≤ trdeg K A := by
    apply (Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp
    rw [hP]
    exact (by norm_num : (2 : Cardinal.{u}) + 1 = 3).trans_le hThree
  have hHigh := trdeg_le_of_injective A.val Subtype.val_injective
  rw [hE] at hHigh
  exact le_antisymm hHigh hLow

local instance parameterDimensionBaseIntegral (K : Type u) [Field K] :
    IsIntegral (toricScheme K) := toricScheme_isIntegral K

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

variable (K : Type u) [Field K] [CharZero K] [CharZero (toricScheme K).functionField]

private abbrev E := RatFunc (KummerField (branchScrollGenericCubicRatios K))
private abbrev B := BranchAlgebra (hBranchChartSections K 0)

/-- The finite type parameter algebra in the normalized threefold's
rational-line construction has transcendence degree exactly two. -/
theorem hBranchNormalization_rationalLineParameter_trdeg_eq_two
    (A : Subalgebra K (E K)) {d : Polynomial A} (hd : d ≠ 0)
    (g : B K →ₐ[K] Localization.Away d) (hg : Function.Injective g) :
    trdeg K A = 2 :=
  rationalLine_parameter_trdeg_eq_two
    (rationalLineBase_trdeg_eq_two K (KummerField (branchScrollGenericCubicRatios K))) A hd
    (g.comp (hBranchNormalization_chart_groundCoordinates K))
    (hg.comp (hBranchNormalization_chart_groundCoordinates_injective K))

end

end Uniruledness.AbelianCover
