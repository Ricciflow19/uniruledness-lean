import Uniruledness.AbelianCover.MorseBandRegularCutFillings
import Uniruledness.AbelianCover.RegularBandFlow

/-! Regular level transport in a closed compact Morse band. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- The compact regular band between two levels can be
slightly enlarged and supplies an ambient diffeomorphism. -/
theorem exists_ambientDiffeomorph_between_regular_levels
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    {a b : ℝ} (hab : a ≤ b)
    (hReg : ∀ x, f x ∈ Icc a b → mfderiv (J ι) R f x ≠ 0) :
    ∃ D : M ≃ₘ^∞⟮J ι, J ι⟯ M, ∀ x, f x = a ↔ f (D x) = b := by
  obtain ⟨δa, hδa, hA⟩ := exists_closed_regular_height_window f hFinite a
    (fun x hx => hReg x (hx.symm ▸ ⟨le_rfl, hab⟩))
  obtain ⟨δb, hδb, hB⟩ := exists_closed_regular_height_window f hFinite b
    (fun x hx => hReg x (hx.symm ▸ ⟨hab, le_rfl⟩))
  have hReg' (x : M) (hx : f x ∈ Icc (a - δa) (b + δb)) : mfderiv (J ι) R f x ≠ 0 := by
    rcases le_total a (f x) with hLow | hLow
    · rcases le_total (f x) b with hHigh | hHigh
      · exact hReg x ⟨hLow, hHigh⟩
      · exact hB x ⟨(sub_le_self _ hδb.le).trans hHigh, hx.2⟩
    · exact hA x ⟨hx.1, hLow.trans (le_add_of_nonneg_right hδa.le)⟩
  exact exists_compactRegularBand_ambientDiffeomorph f hf
    (show a ∈ Ioo (a - δa) (b + δb) from
      ⟨sub_lt_self _ hδa, hab.trans_lt (lt_add_of_pos_right _ hδb)⟩)
    (show b ∈ Ioo (a - δa) (b + δb) from
      ⟨(sub_lt_self _ hδa).trans_le hab, lt_add_of_pos_right _ hδb⟩)
    (hCompact _ _) hReg'

/-- Restrict an ambient diffeomorphism that carries one
height level onto another to those level sets. -/
def ambientDiffeomorphLevelHomeomorph (f : M → ℝ) {a b : ℝ}
    (D : M ≃ₘ^∞⟮J ι, J ι⟯ M) (hD : ∀ x, f x = a ↔ f (D x) = b) :
    {x : M // f x = a} ≃ₜ {x : M // f x = b} where
  toFun x := ⟨D x.val, (hD x.val).mp x.property⟩
  invFun y := ⟨D.symm y.val, (hD (D.symm y.val)).mpr (by rw [D.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (D.symm_apply_apply x.val)
  right_inv y := Subtype.ext (D.apply_symm_apply y.val)
  continuous_toFun := (D.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (D.symm.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _

end

end Uniruledness.AbelianCover
