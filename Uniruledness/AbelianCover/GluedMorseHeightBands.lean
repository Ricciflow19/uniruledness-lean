import Uniruledness.AbelianCover.HeightBandTransitionFromMarkedLevel
import Uniruledness.AbelianCover.OpenOverlapSmoothHeight
import Uniruledness.AbelianCover.CompactHeightBandInOpenGluing

/-! Glue two smooth heights through a common marked regular level.
The marked overlap preserves the heights, critical sets and compact bands. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M N : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]

private theorem isCompact_lifted_into_open {X : Type} [TopologicalSpace X]
    (U : Opens X) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (x : K) : U := ⟨x.val, hKU x.property⟩
  have hF : Continuous f := continuous_subtype_val.subtype_mk _
  have hIm : range f = (Subtype.val : U → X) ⁻¹' K := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
  rw [← hIm]
  exact isCompact_range hF

set_option maxHeartbeats 12100000 in
omit [DecidableEq I] [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- A height-preserving transition between open collars glues their
heights, critical sets and compact bands. -/
theorem exists_gluedHeight_of_heightPreservingOpenOverlap
    (f : M → ℝ) (g : N → ℝ)
    (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {l a u : ℝ} (ha : a ∈ Ioo l u) :
    let U := heightBandLowerOpen f hf.continuous u
    let V := heightBandUpperOpen g hg.continuous l
    ∀ (e : OpenPartialHomeomorph U V)
      (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
      (hei : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target)
      (_hES : e.source = {x | l < f x.val}) (_hET : e.target = {y | g y.val < u})
      (_hEq : ∀ x ∈ e.source, g (e x).val = f x.val),
      letI := openOverlapChartedSpace (E := I → ℝ) e
      letI := openOverlapGlue_isManifold e he hei
      T2Space (OpenOverlapGlue e) ∧
      ∃ F : OpenOverlapGlue e → ℝ,
        ContMDiff (J (I → ℝ)) R ∞ F ∧
        (∀ x, F (openOverlapGlueInl e x) = f x.val) ∧ (∀ y, F (openOverlapGlueInr e y) = g y.val) ∧
        {z | mfderiv (J (I → ℝ)) R F z = 0} =
          openOverlapGlueInl e '' {x | mfderiv (J (I → ℝ)) R f x.val = 0} ∪
          openOverlapGlueInr e '' {y | mfderiv (J (I → ℝ)) R g y.val = 0} ∧
        ∀ lo hi : ℝ, IsCompact (f ⁻¹' Icc lo (min hi a)) → IsCompact (g ⁻¹' Icc (max lo a) hi) →
          IsCompact (F ⁻¹' Icc lo hi) := by
  intro U V e he hei hES hET hEq
  let := openOverlapChartedSpace (E := I → ℝ) e
  let := openOverlapGlue_isManifold e he hei
  let f₀ (x : U) := f x.val
  let g₀ (y : V) := g y.val
  have hf₀ : ContMDiff (J (I → ℝ)) R ∞ f₀ := hf.comp contMDiff_subtype_val
  have hg₀ : ContMDiff (J (I → ℝ)) R ∞ g₀ := hg.comp contMDiff_subtype_val
  obtain ⟨F, hF, hLeft, hRight, hCrit⟩ :=
    openOverlapGlue_exists_smoothHeight e he hei f₀ g₀ hf₀ hg₀ (fun x hx => (hEq x hx).symm)
  let r : U → ℝ := fun x => - f₀ x
  let s : V → ℝ := fun y => - g₀ y
  have hRad (x : U) (hx : x ∈ e.source) : r x = s (e x) := congrArg Neg.neg (hEq x hx).symm
  have hS : e.source = r ⁻¹' Iio (-l) := by
    rw [hES]
    ext x
    exact (neg_lt_neg_iff : - f x.val < -l ↔ l < f x.val).symm
  have hT : e.target = s ⁻¹' Ioi (-u) := by
    rw [hET]
    ext y
    exact (neg_lt_neg_iff : -u < -g y.val ↔ g y.val < u).symm
  have hHaus : T2Space (OpenOverlapGlue e) :=
    openOverlapGlue_t2Space (isClosed_overlapGraph_of_radialStrip e r s hf₀.continuous.neg
      hg₀.continuous.neg (-l) (fun y => neg_lt_neg y.property) hS hRad)
  have hfCrit (x : U) : mfderiv (J (I → ℝ)) R f₀ x = 0 ↔ mfderiv (J (I → ℝ)) R f x.val = 0 :=
    (smoothHeight_critical_iff_in_localDiffeomorph_piece (fun _ => rfl)
      (isLocalDiffeomorph_opensInclusion (I := J (I → ℝ)) U) hf x).symm
  have hgCrit (y : V) : mfderiv (J (I → ℝ)) R g₀ y = 0 ↔ mfderiv (J (I → ℝ)) R g y.val = 0 :=
    (smoothHeight_critical_iff_in_localDiffeomorph_piece (fun _ => rfl)
      (isLocalDiffeomorph_opensInclusion (I := J (I → ℝ)) V) hg y).symm
  refine ⟨hHaus, F, hF, hLeft, hRight, ?_, ?_⟩
  · rw [hCrit]
    congr 2
    · ext x
      exact hfCrit x
    · ext y
      exact hgCrit y
  · intro lo hi hLo hHi
    have hSub₀ : f ⁻¹' Icc lo (min hi a) ⊆ U := fun _ h => (h.2.trans (min_le_right _ _)).trans_lt ha.2
    have hSub₁ : g ⁻¹' Icc (max lo a) hi ⊆ V := fun _ h => ha.1.trans_le ((le_max_right _ _).trans h.1)
    have hL₀ := isCompact_lifted_into_open U hLo hSub₀
    have hL₁ := isCompact_lifted_into_open V hHi hSub₁
    have hK' : IsCompact {x | f₀ x ∈ Icc lo hi ∧ -a ≤ r x} := by
      convert hL₀ using 1
      ext x
      change (f x.val ∈ Icc lo hi ∧ -a ≤ -f x.val) ↔ f x.val ∈ Icc lo (min hi a)
      simp [Icc, le_min_iff, and_assoc]
    have hL' : IsCompact {y | g₀ y ∈ Icc lo hi ∧ s y ≤ -a} := by
      convert hL₁ using 1
      ext y
      change (g y.val ∈ Icc lo hi ∧ -g y.val ≤ -a) ↔ g y.val ∈ Icc (max lo a) hi
      simp [Icc, max_le_iff, and_assoc, and_comm]
    exact isCompact_openOverlapGlue_heightBand e F f₀ r g₀ s hLeft hRight
      (neg_lt_neg ha.2) (neg_lt_neg ha.1) hS hT hRad hK' hL'

set_option maxHeartbeats 15100000 in
/-- A smooth identification of two marked regular levels gives
a Hausdorff smooth gluing of the adjacent height windows. The
height is the original height in either piece. -/
theorem exists_gluedHeight_of_markedRegularLevel
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {l a u : ℝ} (ha : a ∈ Ioo l u) {d : ℕ}
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g a d)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (g ⁻¹' Icc l u))
    (hRf : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hRg : ∀ y, g y ∈ Icc l u → mfderiv (J (I → ℝ)) R g y ≠ 0)
    (x₀ : {x // f x = a}) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    let U := heightBandLowerOpen f hf.continuous u
    let V := heightBandUpperOpen g hg.continuous l
    ∀ D : {x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {y // g y = a},
      ∃ (e : OpenPartialHomeomorph U V)
        (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
        (hei : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := I → ℝ) e
        letI := openOverlapGlue_isManifold e he hei
        T2Space (OpenOverlapGlue e) ∧
        e.source = {x | l < f x.val} ∧ e.target = {y | g y.val < u} ∧
        (∀ x : U, ∀ h : f x.val = a, (e x).val = (D ⟨x.val, h⟩).val) ∧
        ∃ F : OpenOverlapGlue e → ℝ,
          ContMDiff (J (I → ℝ)) R ∞ F ∧
          (∀ x, F (openOverlapGlueInl e x) = f x.val) ∧ (∀ y, F (openOverlapGlueInr e y) = g y.val) ∧
          {z | mfderiv (J (I → ℝ)) R F z = 0} =
            openOverlapGlueInl e '' {x | mfderiv (J (I → ℝ)) R f x.val = 0} ∪
            openOverlapGlueInr e '' {y | mfderiv (J (I → ℝ)) R g y.val = 0} ∧
          ∀ lo hi : ℝ, IsCompact (f ⁻¹' Icc lo (min hi a)) → IsCompact (g ⁻¹' Icc (max lo a) hi) →
            IsCompact (F ⁻¹' Icc lo hi) := by
  let := A.chartedSpace
  let := B.chartedSpace
  intro U V D
  obtain ⟨e, hES, hET, he, hei, hEq, hD⟩ :=
    exists_heightBand_open_overlap_of_markedLevelDiffeomorph f g hf hg ha A B hK hL hRf hRg x₀ D
  obtain ⟨hHaus, F, hF, hLeft, hRight, hCrit, hComp⟩ :=
    exists_gluedHeight_of_heightPreservingOpenOverlap f g hf hg ha e he hei hES hET hEq
  exact ⟨e, he, hei, hHaus, hES, hET, hD, F, hF, hLeft, hRight, hCrit, hComp⟩

end

end Uniruledness.AbelianCover
