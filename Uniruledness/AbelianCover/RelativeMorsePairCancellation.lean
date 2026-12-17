import Uniruledness.AbelianCover.AnisotropicMorseCancellationInHeightWindow
import Uniruledness.AbelianCover.ClosedRegularBandLevelTransport
import Uniruledness.AbelianCover.HeightChangeAtRegularLevels

/-! An interior height change that cancels the only two critical
points identifies the original, exactly marked boundary levels. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ
private abbrev L (d : ℕ) := J (Fin d → ℝ)

variable {I M E V : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 6800000 in
/-- A compactly supported change inside a closed height band identifies
the original boundary levels as soon as the modified band is regular. -/
theorem exists_originalLevelDiffeomorph_of_supported_regular_height_change
    {f g : M → ℝ} (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {a b : ℝ} (hab : a < b) {d : ℕ} (hDim : Fintype.card I = d + 1)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (hCompact : IsCompact (f ⁻¹' Icc a b)) {K : Set M}
    (hEq : EqOn g f Kᶜ) (hfK : MapsTo f K (Ioo a b)) (hgK : MapsTo g K (Ioo a b))
    (hReg : ∀ x, g x ∈ Icc a b → mfderiv (J (I → ℝ)) R g x ≠ 0) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    Nonempty ({x // f x = a} ≃ₘ^∞⟮L d, L d⟯ {x // f x = b}) := by
  let := A.chartedSpace
  let := B.chartedSpace
  have hBand : g ⁻¹' Icc a b = f ⁻¹' Icc a b := by
    ext x
    by_cases hx : x ∈ K
    · exact iff_of_true (Ioo_subset_Icc_self (hgK hx)) (Ioo_subset_Icc_self (hfK hx))
    · change g x ∈ Icc a b ↔ f x ∈ Icc a b
      rw [hEq hx]
  have hAtA (x : M) : f x = a ↔ g x = a := by
    by_cases hx : x ∈ K
    · exact iff_of_false (hfK hx).1.ne' (hgK hx).1.ne'
    · rw [hEq hx]
  have hAtB (x : M) : g x = b ↔ f x = b := by
    by_cases hx : x ∈ K
    · exact iff_of_false (hgK hx).2.ne (hfK hx).2.ne
    · rw [hEq hx]
  obtain ⟨A'⟩ := exists_regularLevelAtlas g a d hDim hg
    (fun x hx => hReg x (hx.symm ▸ ⟨le_rfl, hab.le⟩))
  obtain ⟨B'⟩ := exists_regularLevelAtlas g b d hDim hg
    (fun x hx => hReg x (hx.symm ▸ ⟨hab.le, le_rfl⟩))
  obtain ⟨D, hD⟩ := exists_closedRegularBand_ambientDiffeomorph g hg
    (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
    (hBand.symm ▸ hCompact) hReg
  let := A'.chartedSpace
  let := B'.chartedSpace
  exact ⟨((A.diffeomorphOfSameLevel A' hAtA).trans
    (A'.ambientDiffeomorphToLevel B' D hD)).trans (B'.diffeomorphOfSameLevel B hAtB)⟩

/-- Removing the critical pair inside a compact band identifies the two
original boundary levels. The chart and the perturbation only enter
through the equality of critical sets and the support conditions. -/
theorem exists_originalLevelDiffeomorph_of_supported_morse_pair_removal
    {f g : M → ℝ} (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {a b : ℝ} (hab : a < b) {d : ℕ} (hDim : Fintype.card I = d + 1)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (hK : IsCompact (f ⁻¹' Icc a b)) {p q : M}
    (hCritBand : {x | f x ∈ Icc a b ∧ mfderiv (J (I → ℝ)) R f x = 0} = {p, q})
    {K : Set M} (hEq : EqOn g f Kᶜ) (hfK : MapsTo f K (Ioo a b)) (hgK : MapsTo g K (Ioo a b))
    (hRemoved : {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} \ {p, q}) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    Nonempty ({x // f x = a} ≃ₘ^∞⟮L d, L d⟯ {x // f x = b}) := by
  have hReg (x : M) (hx : g x ∈ Icc a b) : mfderiv (J (I → ℝ)) R g x ≠ 0 := by
    intro he
    have hxCrit : x ∈ {y | mfderiv (J (I → ℝ)) R g y = 0} := he
    rw [hRemoved] at hxCrit
    have hF : f x ∈ Icc a b := by
      by_cases hxK : x ∈ K
      · exact Ioo_subset_Icc_self (hfK hxK)
      · rwa [← hEq hxK]
    exact hxCrit.2 (hCritBand ▸ (show x ∈ {y | f y ∈ Icc a b ∧ mfderiv (J (I → ℝ)) R f y = 0}
      from ⟨hF, hxCrit.1⟩))
  exact exists_originalLevelDiffeomorph_of_supported_regular_height_change hg
    hab hDim A B hK hEq hfK hgK hReg

set_option maxHeartbeats 7600000 in
/-- The width criterion gives a diffeomorphism between the original
ends of a compact band having exactly the indicated index-adjacent pair. -/
theorem exists_originalLevelDiffeomorph_of_anisotropic_morse_pair_cancellation :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (J (I → ℝ)) R ∞ f →
      ∀ (p q : M), f p < f q →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (J (ℝ × (E × V))) (J (I → ℝ)) ∞ T T.source →
      ContMDiffOn (J (I → ℝ)) (J (ℝ × (E × V))) ∞ T.symm T.target →
      ∀ l u rNegative rPositive a b : ℝ, l < 0 → 1 < u → 0 < rNegative → 0 < rPositive →
      f q < b → C * (f q - f p) < min (rNegative ^ 2) (f p - a) →
      Icc l u ×ˢ (closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive) ⊆ T.source →
      T (0, 0) = p → T (1, 0) = q →
      {x ∈ T.target | mfderiv (J (I → ℝ)) R f x = 0} = {p, q} →
      IsCompact (f ⁻¹' Icc a b) →
      {x | f x ∈ Icc a b ∧ mfderiv (J (I → ℝ)) R f x = 0} = {p, q} →
      ∀ d, Fintype.card I = d + 1 →
      ∀ (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d),
      let H := extendedConnectingOrbitHeight (f p) (f q) 1
      f q < H l → H u < f p →
      (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) →
      letI := A.chartedSpace
      letI := B.chartedSpace
      Nonempty ({x // f x = a} ≃ₘ^∞⟮L d, L d⟯ {x // f x = b}) := by
  obtain ⟨C, hC, hCancel⟩ :=
    exists_cancel_anisotropic_morse_tube_in_height_window (E := E) (V := V) (D := I → ℝ) (M := M)
  refine ⟨C, hC, ?_⟩
  intro f hf p q hpq T hT hTi l u rNegative rPositive a b hl hu hrN hrP hb hGap hDomain hp hq hCrit hK hCritBand
    d hDim A B
  dsimp only
  intro hLeft hRight hProfile
  obtain ⟨g, hg, ⟨K, _, _, hEq, hfK, hgK⟩, hRemoved⟩ :=
    hCancel f hf p q hpq T hT hTi l u rNegative rPositive a b hl hu hrN hrP hb hGap hDomain hp hq hCrit
      hLeft hRight hProfile
  have hap : a < f p := by linarith [hGap.trans_le (min_le_right _ _), mul_pos hC (sub_pos.mpr hpq)]
  exact exists_originalLevelDiffeomorph_of_supported_morse_pair_removal hg
    (hap.trans (hpq.trans hb)) hDim A B hK hCritBand hEq hfK hgK hRemoved

end

end Uniruledness.AbelianCover
