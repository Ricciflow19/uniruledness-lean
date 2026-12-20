import Uniruledness.AbelianCover.UpperIndexOrderedMorseBandPSC
import Uniruledness.AbelianCover.PartialDiffeomorphismOfRegularLevels
import Uniruledness.AbelianCover.RegularBandFlow

/-! The intrinsic smooth regular level is independent of its defining
height, and nearby regular levels across a compact critical-free band
are diffeomorphic with their prescribed atlases. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  {f g : M → ℝ} {a b : ℝ} {d : ℕ}

/-- The identity on a common level is a diffeomorphism in the two
specified smooth regular-level atlases. -/
def RegularLevelAtlas.diffeomorphOfEqualLevel
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g b d)
    (h : ∀ x, f x = a ↔ g x = b) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    {x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {x // g x = b} := by
  letI := A.chartedSpace
  letI := B.chartedSpace
  let D (x : {x // f x = a}) : {x // g x = b} := ⟨x.val, (h x.val).mp x.property⟩
  let E (x : {x // g x = b}) : {x // f x = a} := ⟨x.val, (h x.val).mpr x.property⟩
  exact {
    toFun := D
    invFun := E
    left_inv := fun x => Subtype.ext rfl
    right_inv := fun x => Subtype.ext rfl
    contMDiff_toFun := (B.contMDiff_into_iff (J (Fin d → ℝ)) D).mpr A.contMDiff_subtype_val
    contMDiff_invFun := (A.contMDiff_into_iff (J (Fin d → ℝ)) E).mpr B.contMDiff_subtype_val }

variable [T2Space M] [SigmaCompactSpace M]

/-- Across a regular compact band whose endpoints may be prescribed
inside a larger proper Morse height, identify the full regular levels
with their supplied atlases. -/
theorem exists_regularLevelDiffeomorph_of_compact_critical_free_height_band
    (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite) (hab : a ≤ b)
    (hReg : ∀ x, f x ∈ Icc a b → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    Nonempty ({x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {x // f x = b}) := by
  obtain ⟨ε, hε, hSep⟩ := exists_larger_interval_with_same_finite_points (hFinite.image f) hab
  have hRa (x : M) (hx : f x ∈ Icc (a - ε) (b + ε)) : mfderiv (J (I → ℝ)) R f x ≠ 0 :=
    fun hc => hReg x (hSep ⟨⟨x, hc, rfl⟩, hx⟩) hc
  obtain ⟨D, hD⟩ := exists_compactRegularBand_ambientDiffeomorph f hf
    (show a ∈ Ioo (a - ε) (b + ε) from ⟨by linarith, by linarith⟩)
    (show b ∈ Ioo (a - ε) (b + ε) from ⟨by linarith, by linarith⟩) (hCompact _ _) hRa
  exact ⟨A.restrictDiffeomorph B D hD⟩

end

end Uniruledness.AbelianCover
