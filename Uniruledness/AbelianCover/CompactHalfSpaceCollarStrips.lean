import Uniruledness.AbelianCover.CylindricalCollarTime

/-! Open and compact strips in a half-space product collar,
expressed by inequalities on the collar time. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private abbrev H₁ := 𝓡∂ 1

variable {E F H K P W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace W] [ChartedSpace K W]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {V : Opens HalfLine} {U : Opens W}

/-- The points of the collar whose time belongs to the given set. -/
def smoothHalfSpaceCollarStrip (D : (P × V) ≃ₘ^∞⟮I.prod H₁, J⟯ U) (S : Set ℝ) : Set W :=
  Subtype.val '' (D '' {p : P × V | p.2.val.val 0 ∈ S})

/-- A strip defined by an open time condition is open in the
manifold. -/
theorem isOpen_smoothHalfSpaceCollarStrip
    (D : (P × V) ≃ₘ^∞⟮I.prod H₁, J⟯ U) {S : Set ℝ} (hS : IsOpen S) :
    IsOpen (smoothHalfSpaceCollarStrip D S) := by
  have hCoord : Continuous (fun u : HalfLine => u.val 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
  exact U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (D.toHomeomorph.isOpenMap _ (hS.preimage (hCoord.comp (continuous_subtype_val.comp continuous_snd))))

/-- A closed strip from the boundary to a nonnegative time is
compact when the collar section is compact. -/
theorem isCompact_smoothHalfSpaceCollar_closedStrip [CompactSpace P]
    (D : (P × V) ≃ₘ^∞⟮I.prod H₁, J⟯ U) {r : ℝ}
    (hV : ∀ u : HalfLine, u.val 0 ≤ r → u ∈ V) :
    IsCompact (smoothHalfSpaceCollarStrip D (Iic r)) := by
  let T := Icc (0 : ℝ) r
  letI : CompactSpace T := isCompact_iff_compactSpace.mp (show IsCompact T from isCompact_Icc)
  let L : ℝ →L[ℝ] E₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hL (t : ℝ) : L t 0 = t := by simp [L]
  let b (t : T) : HalfLine := ⟨L t.val, by rw [hL]; exact t.property.1⟩
  let c (t : T) : V := ⟨b t, hV (b t) (by change L t.val 0 ≤ r; rw [hL]; exact t.property.2)⟩
  have hb : Continuous b := (L.continuous.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous c := hb.subtype_mk _
  let F (z : P × T) : W := (D (z.1, c z.2)).val
  have hF : Continuous F := continuous_subtype_val.comp (D.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
  have hRange : range F = smoothHalfSpaceCollarStrip D (Iic r) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have ht : (c z.2).val.val 0 ∈ Iic r := by
        change L z.2.val 0 ≤ r
        rw [hL]
        exact z.2.property.2
      exact ⟨D (z.1, c z.2), ⟨(z.1, c z.2), ht, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      let t : T := ⟨p.2.val.val 0, p.2.val.property, hp⟩
      have he : c t = p.2 := by
        apply Subtype.ext
        apply Subtype.ext
        ext i
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        exact hL t.val
      refine ⟨(p.1, t), ?_⟩
      change (D (p.1, c t)).val = (D p).val
      rw [he, Prod.mk.eta]
  exact hRange ▸ isCompact_range hF

end

end Uniruledness.AbelianCover
