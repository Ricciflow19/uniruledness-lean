import Uniruledness.AbelianCover.CollaredOpenOverlapGluing

/-! Compact height bands in a collar gluing can be covered by two
compact radial cores. -/

namespace Uniruledness.AbelianCover

open Function Set Topology

noncomputable section

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- Cut a height band along a shared radial coordinate. If each
closed radial core is compact, the corresponding height band of
the glued function is compact. -/
theorem isCompact_openOverlapGlue_heightBand
    (e : OpenPartialHomeomorph M N)
    (F : OpenOverlapGlue e → ℝ) (f r : M → ℝ) (g s : N → ℝ)
    (hF : ∀ x, F (openOverlapGlueInl e x) = f x)
    (hG : ∀ y, F (openOverlapGlueInr e y) = g y)
    {a c b l u : ℝ} (hac : a < c) (hcb : c < b)
    (hSource : e.source = r ⁻¹' Iio b) (hTarget : e.target = s ⁻¹' Ioi a)
    (hRadial : ∀ x ∈ e.source, r x = s (e x))
    (hK : IsCompact {x | f x ∈ Icc l u ∧ c ≤ r x})
    (hL : IsCompact {y | g y ∈ Icc l u ∧ s y ≤ c}) :
    IsCompact (F ⁻¹' Icc l u) := by
  let i := openOverlapGlueInl e
  let j := openOverlapGlueInr e
  let K := {x | f x ∈ Icc l u ∧ c ≤ r x}
  let L := {y | g y ∈ Icc l u ∧ s y ≤ c}
  have hUnion : i '' K ∪ j '' L = F ⁻¹' Icc l u := by
    ext z
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact show F (i x) ∈ Icc l u from (hF x).symm ▸ hx.1
      · exact show F (j y) ∈ Icc l u from (hG y).symm ▸ hy.1
    · intro hz
      rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · have hx : f x ∈ Icc l u := hF x ▸ hz
        rcases le_or_gt c (r x) with h | h
        · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
        · have hxs : x ∈ e.source := hSource.symm ▸ h.trans hcb
          have hEq : i x = j (e x) := (openOverlapGlueInl_eq_inr_iff e x (e x)).mpr ⟨hxs, rfl⟩
          have hy : g (e x) ∈ Icc l u :=
            ((hG _).symm.trans (congrArg F hEq).symm).symm ▸ (show F (i x) ∈ Icc l u from hz)
          exact Or.inr ⟨e x, ⟨hy, hRadial x hxs ▸ h.le⟩, hEq.symm⟩
      · have hy : g y ∈ Icc l u := hG y ▸ hz
        rcases le_or_gt (s y) c with h | h
        · exact Or.inr ⟨y, ⟨hy, h⟩, rfl⟩
        · have hyt : y ∈ e.target := hTarget.symm ▸ hac.trans h
          have hxs := e.map_target hyt
          have he := e.right_inv hyt
          have hEq : i (e.symm y) = j y := (openOverlapGlueInl_eq_inr_iff e (e.symm y) y).mpr ⟨hxs, he⟩
          have hx : f (e.symm y) ∈ Icc l u :=
            ((hF _).symm.trans (congrArg F hEq)).symm ▸ (show F (j y) ∈ Icc l u from hz)
          have hr : r (e.symm y) = s y := (hRadial _ hxs).trans (congrArg s he)
          exact Or.inl ⟨e.symm y, ⟨hx, hr.symm ▸ h.le⟩, hEq⟩
  rw [← hUnion]
  exact (hK.image (openOverlapGlueInl_isOpenEmbedding e).continuous).union
    (hL.image (openOverlapGlueInr_isOpenEmbedding e).continuous)

end

end Uniruledness.AbelianCover
