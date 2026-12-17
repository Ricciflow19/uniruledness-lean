import Uniruledness.AbelianCover.LogCotangentLocalization
import Uniruledness.AbelianCover.ModulePrincipalCoverDescent

/-!
# Localization of regular differential images inside rational differentials
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable (K A B L : Type u) [CommRing K] [CommRing A] [CommRing B] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B] [Algebra A L] [Algebra B L]
variable [IsScalarTower K A B] [IsScalarTower K A L] [IsScalarTower K B L] [IsScalarTower A B L]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image of the cotangent module on a localization is
the localized span of the original regular cotangent image. -/
theorem kaehlerDifferential_range_localization (S : Submonoid A) [IsLocalization S B] :
    Submodule.span B ((KaehlerDifferential.map K K A L).range : Set Ω[L⁄K]) =
      (KaehlerDifferential.map K K B L).range := by
  let p := KaehlerDifferential.map K K A L
  let q := KaehlerDifferential.map K K B L
  let F := Submodule.span B (p.range : Set Ω[L⁄K])
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨KaehlerDifferential.map K K A B x, kaehlerDifferential_map_tower K A B L x⟩
  · have h : Submodule.span B (Set.range (KaehlerDifferential.map K K A B ∘ D K A)) ≤ F.comap q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      change q (KaehlerDifferential.map K K A B (D K A x)) ∈ F
      rw [kaehlerDifferential_map_tower K A B L]
      exact Submodule.subset_span ⟨D K A x, rfl⟩
    rintro _ ⟨x, rfl⟩
    apply h
    rw [KaehlerDifferential.span_range_map_derivation_of_isLocalization K A B S]
    trivial

/-- A rational differential is in the regular image on a principal
open exactly when a power of the denominator makes it regular. -/
theorem kaehlerDifferential_range_away_mem_iff (r : A) [IsLocalization.Away r B] (x : Ω[L⁄K]) :
    x ∈ (KaehlerDifferential.map K K B L).range ↔
      ∃ n : ℕ, r ^ n • x ∈ (KaehlerDifferential.map K K A L).range := by
  rw [← kaehlerDifferential_range_localization K A B L (Submonoid.powers r)]
  exact submodule_span_localizationAway_mem_iff (KaehlerDifferential.map K K A L).range r x

variable [IsDomain A] [IsDomain B] [IsFractionRing A L] [IsFractionRing B L]

/-- The equation-generated logarithmic lattice has the same
denominator-clearing description on a principal open. -/
theorem equationLogCotangent_away_mem_iff {ι : Type*} (s : ι → A) (r : A)
    [IsLocalization.Away r B] (x : Ω[L⁄K]) :
    x ∈ equationLogCotangent K B L (algebraMap A B ∘ s) ↔
      ∃ n : ℕ, r ^ n • x ∈ equationLogCotangent K A L s := by
  rw [← equationLogCotangent_localization K A B L (Submonoid.powers r)]
  exact submodule_span_localizationAway_mem_iff (equationLogCotangent K A L s) r x

end

end Uniruledness.AbelianCover
