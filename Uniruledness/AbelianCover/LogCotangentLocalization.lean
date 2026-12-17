import Mathlib.RingTheory.Etale.Kaehler
import Uniruledness.AbelianCover.LogCotangentEquationUnits

/-!
# Localizing a logarithmic cotangent module in the common fraction field
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable (K A B L : Type u) [CommRing K] [CommRing A] [CommRing B] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B] [Algebra A L] [Algebra B L]
variable [IsScalarTower K A B] [IsScalarTower K A L] [IsScalarTower K B L] [IsScalarTower A B L]

set_option backward.isDefEq.respectTransparency false in
theorem kaehlerDifferential_map_tower (x : Ω[A⁄K]) :
    KaehlerDifferential.map K K B L (KaehlerDifferential.map K K A B x) = KaehlerDifferential.map K K A L x := by
  let h := KaehlerDifferential.map K K A L
  let g := ((KaehlerDifferential.map K K B L).restrictScalars A).comp (KaehlerDifferential.map K K A B)
  have he : h = g := by
    apply Derivation.liftKaehlerDifferential_unique
    apply DFunLike.ext
    intro y
    change KaehlerDifferential.map K K A L (D K A y) =
      KaehlerDifferential.map K K B L (KaehlerDifferential.map K K A B (D K A y))
    rw [map_D, map_D, map_D, IsScalarTower.algebraMap_apply A B L]
  exact (DFunLike.congr_fun he x).symm

variable [IsDomain A] [IsDomain B] [IsFractionRing A L] [IsFractionRing B L]

theorem equationDLog_algebraMap (s : A) :
    equationDLog K B L (algebraMap A B s) = equationDLog K A L s := by
  simp only [equationDLog, ← IsScalarTower.algebraMap_apply A B L]

set_option backward.isDefEq.respectTransparency false in
theorem equationLogCotangent_le_restrictScalars {ι : Type*} (s : ι → A) :
    equationLogCotangent K A L s ≤ (equationLogCotangent K B L (algebraMap A B ∘ s)).restrictScalars A := by
  let Q := equationLogCotangent K B L (algebraMap A B ∘ s)
  have hReg : (KaehlerDifferential.map K K B L).range ≤ Q := le_sup_left
  have hLog : Submodule.span B (Set.range (fun i => equationDLog K B L (algebraMap A B (s i)))) ≤ Q := le_sup_right
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    change KaehlerDifferential.map K K A L x ∈ Q
    exact hReg ⟨KaehlerDifferential.map K K A B x, kaehlerDifferential_map_tower K A B L x⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change equationDLog K A L (s i) ∈ Q
    exact hLog (Submodule.subset_span ⟨i, equationDLog_algebraMap K A B L (s i)⟩)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- After localizing an affine chart, extending scalars on the
equation-generated logarithmic module gives exactly the logarithmic
module of the restricted equations. -/
theorem equationLogCotangent_localization {ι : Type*} (M : Submonoid A) [IsLocalization M B] (s : ι → A) :
    Submodule.span B (equationLogCotangent K A L s : Set Ω[L⁄K]) = equationLogCotangent K B L (algebraMap A B ∘ s) := by
  let Q := Submodule.span B (equationLogCotangent K A L s : Set Ω[L⁄K])
  let P := equationLogCotangent K A L s
  let g := KaehlerDifferential.map K K B L
  have hRegA : (KaehlerDifferential.map K K A L).range ≤ P := le_sup_left
  have hLogA : Submodule.span A (Set.range (fun i => equationDLog K A L (s i))) ≤ P := le_sup_right
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact equationLogCotangent_le_restrictScalars K A B L s
  · have hGenerators : Submodule.span B (Set.range (KaehlerDifferential.map K K A B ∘ D K A)) ≤ Q.comap g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      change g (KaehlerDifferential.map K K A B (D K A x)) ∈ Q
      rw [kaehlerDifferential_map_tower K A B L]
      exact Submodule.subset_span (hRegA ⟨D K A x, rfl⟩)
    have hReg : g.range ≤ Q := by
      rintro _ ⟨x, rfl⟩
      apply hGenerators
      rw [KaehlerDifferential.span_range_map_derivation_of_isLocalization K A B M]
      trivial
    refine sup_le hReg (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    change equationDLog K B L (algebraMap A B (s i)) ∈ Q
    rw [equationDLog_algebraMap K A B L]
    exact Submodule.subset_span (hLogA (Submodule.subset_span ⟨i, rfl⟩))

end

end Uniruledness.AbelianCover
