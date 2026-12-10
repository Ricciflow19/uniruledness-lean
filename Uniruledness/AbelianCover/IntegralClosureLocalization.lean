import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Localizing the affine integral closure
-/

namespace Uniruledness.AbelianCover

variable (A B Aₘ Bₘ L : Type*) [CommRing A] [CommRing B] [CommRing Aₘ] [CommRing Bₘ]
variable [IsDomain Bₘ] [Field L] [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L]
variable [IsIntegralClosure B A L]
variable (M : Submonoid A) [Algebra A Aₘ] [IsLocalization M Aₘ]
variable [Algebra B Bₘ] [IsLocalization (Algebra.algebraMapSubmonoid B M) Bₘ]
variable [Algebra A Bₘ] [IsScalarTower A B Bₘ] [Algebra Aₘ Bₘ] [IsScalarTower A Aₘ Bₘ]
variable [Algebra Aₘ L] [IsScalarTower A Aₘ L]
variable [Algebra Bₘ L] [IsScalarTower B Bₘ L] [IsScalarTower Aₘ Bₘ L]

include A B M in
set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Localizing an affine integral closure gives the integral closure of
the localized base in the same field. -/
theorem isIntegralClosure_of_localizedAlgebra :
    IsIntegralClosure Bₘ Aₘ L := by
  let T := Algebra.algebraMapSubmonoid B M
  have hB : Function.Injective (algebraMap B L) :=
    IsIntegralClosure.algebraMap_injective B A L
  have hInj : Function.Injective (algebraMap Bₘ L) := by
    intro x y hxy
    have hz : algebraMap Bₘ L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.surj T (x - y)
    have hValue := congrArg (algebraMap Bₘ L) hb
    have hb₀ : algebraMap B L b = 0 := by
      rw [map_mul, hz, zero_mul, ← IsScalarTower.algebraMap_apply B Bₘ L] at hValue
      exact hValue.symm
    have hZero : b = 0 := hB (hb₀.trans (map_zero _).symm)
    rw [hZero, map_zero] at hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (IsLocalization.map_units Bₘ m).ne_zero)
  letI : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  letI : Algebra.IsIntegral Aₘ Bₘ := by
    refine ⟨?_⟩
    change (algebraMap Aₘ Bₘ).IsIntegral
    rw [IsLocalization.algebraMap_eq_map_map_submonoid (S := B) (M := M) (Rₘ := Aₘ) (Sₘ := Bₘ)]
    exact isIntegral_localization
  refine ⟨hInj, fun {z} => ?_⟩
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M z hz
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp ha
    let m : T := ⟨algebraMap A B a, Algebra.mem_algebraMapSubmonoid_of_mem a⟩
    refine ⟨IsLocalization.mk' Bₘ b m, ?_⟩
    have hm : algebraMap B L m = algebraMap A L a :=
      (IsScalarTower.algebraMap_apply A B L (a : A)).symm
    have hUnit : IsUnit (algebraMap B L m) := by
      rw [IsScalarTower.algebraMap_apply B Bₘ L]
      exact (IsLocalization.map_units Bₘ m).map (algebraMap Bₘ L)
    have h := congrArg (algebraMap Bₘ L) (IsLocalization.mk'_spec Bₘ b m)
    simp only [map_mul, ← IsScalarTower.algebraMap_apply B Bₘ L, hb] at h
    change algebraMap Bₘ L (IsLocalization.mk' Bₘ b m) * algebraMap B L m = a • z at h
    rw [Submonoid.smul_def, Algebra.smul_def, ← hm, mul_comm (algebraMap B L m) z] at h
    exact mul_right_cancel₀ hUnit.ne_zero h
  · rintro ⟨b, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := Aₘ) b).algebraMap

end Uniruledness.AbelianCover
