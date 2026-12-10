import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A nonzero principal localization has the original fraction field
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {A B F : Type u} [CommRing A] [IsDomain A] [CommRing B] [Field F]
variable [Algebra A B] [Algebra A F] [IsFractionRing A F]

/-- Embed the principal localization in the specified fraction field
of the original ring. -/
def principalAwayToFractionField (r : A) [IsLocalization.Away r B] (hr : r ≠ 0) : B →+* F :=
  IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr
    (fun h => hr (IsFractionRing.injective A F (h.trans (map_zero _).symm))))

theorem principalAwayToFractionField_algebraMap (r : A) [IsLocalization.Away r B] (hr : r ≠ 0) (a : A) :
    principalAwayToFractionField (B := B) (F := F) r hr (algebraMap A B a) = algebraMap A F a := by
  unfold principalAwayToFractionField
  exact IsLocalization.Away.lift_eq (S := B) r _ a

set_option backward.isDefEq.respectTransparency false in
theorem principalAway_algebraMap_injective (r : A) [IsLocalization.Away r B] (hr : r ≠ 0) :
    Function.Injective (algebraMap A B) := by
  apply IsLocalization.injective (M := Submonoid.powers r) B
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hr)

set_option backward.isDefEq.respectTransparency false in
theorem principalAwayToFractionField_injective (r : A) [IsLocalization.Away r B] (hr : r ≠ 0) :
    Function.Injective (principalAwayToFractionField (B := B) (F := F) r hr) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r) _).mpr
  intro x y
  rw [principalAwayToFractionField_algebraMap, principalAwayToFractionField_algebraMap]
  exact (principalAway_algebraMap_injective (B := B) r hr).eq_iff.trans
    (IsFractionRing.injective A F).eq_iff.symm

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original fraction field is also the fraction field of the
nonzero principal localization. -/
theorem principalAway_isFractionRing (r : A) [IsLocalization.Away r B] (hr : r ≠ 0) :
    letI := (principalAwayToFractionField (B := B) (F := F) r hr).toAlgebra
    IsFractionRing B F := by
  letI := (principalAwayToFractionField (B := B) (F := F) r hr).toAlgebra
  let hB := principalAwayToFractionField_injective (B := B) (F := F) r hr
  letI : IsDomain B := Function.Injective.isDomain _ hB
  letI : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq (fun a =>
    (principalAwayToFractionField_algebraMap (B := B) (F := F) r hr a).symm)
  refine ⟨fun s => IsFractionRing.isUnit_map_of_injective hB s, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) x
    have hd : algebraMap A B (d : A) ≠ 0 :=
      fun e => (nonZeroDivisors.ne_zero d.property)
        ((principalAway_algebraMap_injective (B := B) r hr) (e.trans (map_zero _).symm))
    let d' : nonZeroDivisors B := ⟨algebraMap A B (d : A), mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩
    refine ⟨⟨algebraMap A B a, d'⟩, ?_⟩
    change x * algebraMap B F (algebraMap A B (d : A)) =
      algebraMap B F (algebraMap A B a)
    simpa only [← IsScalarTower.algebraMap_apply A B F] using h
  · intro x y h
    exact ⟨1, by rw [hB h]⟩

end

end Uniruledness.AbelianCover
