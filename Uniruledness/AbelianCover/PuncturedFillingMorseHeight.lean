import Uniruledness.AbelianCover.CenteredEuclideanManifoldChart
import Uniruledness.AbelianCover.ProperCylindricalEndAtPuncture
import Uniruledness.AbelianCover.CompactSmoothBordismMorseHeight
import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollar

/-! Puncture the interior of a compact collared filling to
obtain a proper Morse height with a round sphere at one end. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev A (d : ℕ) := 𝓡∂ (d + 1)
private abbrev Interior (d : ℕ) (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) W] [IsManifold (A d) ∞ W] :=
  manifoldInteriorOpen (A d) (M := W)

variable {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
  [IsManifold (A d) ∞ W] [CompactSpace W] [T2Space W]
variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] {I : ModelWithCorners ℝ E H}
  [BoundarylessManifold I P] [CompactSpace P]

set_option maxHeartbeats 10000000 in
/-- The punctured interior has two disjoint cylindrical ends,
one along the boundary marking and one along a round sphere.
The complement of any pair of positive-time open tails is compact. -/
theorem exists_marked_cylindrical_ends_of_punctured_smooth_filling
    (C : SmoothMarkedBoundaryCollar I (A d) P W)
    (hCover : (A d).boundary W ⊆ range C.zeroSection)
    (p : Interior d W) :
    let := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (C₀ : ProperCylindricalEnd (d := d) I P (puncturedManifoldOpen p))
      (C₁ : ProperCylindricalEnd (d := d) (𝓡 d)
        (sphere (0 : Euc (d + 1)) 1) (puncturedManifoldOpen p)),
      Disjoint (C₀.region : Set (puncturedManifoldOpen p)) C₁.region ∧
      (∀ t : ℝ, 0 < t → IsCompact (C₀.openTail t ∪ C₁.openTail t)ᶜ) ∧
      ∀ t : Ioi (0 : ℝ), ∃ G : C(↥unitInterval × P, puncturedManifoldOpen p.val),
        (∀ z, (G (0, z)).val = C.zeroSection z) ∧
        ∀ z, (G (1, z)).val = (C₀.identify (z, t)).val.val.val := by
  let X := Interior d W
  let Y := puncturedManifoldOpen p
  let := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
  let := halfSpaceInteriorReal_isManifold (d := d) (W := W)
  let c := centeredEuclideanManifoldChart (n := d + 1) p
  have hp : p ∈ c.source := centeredEuclideanManifoldChart_mem_source p
  have h₀ : c p = 0 := centeredEuclideanManifoldChart_apply p
  have hInv : c.symm (0 : Euc (d + 1)) = p := h₀ ▸ c.left_inv hp
  have hTarget : (0 : Euc (d + 1)) ∈ c.target := h₀ ▸ c.map_source hp
  obtain ⟨r, hr, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds hTarget)
  let disk : Set X := c.symm '' closedBall 0 r
  let diskW : Set W := Subtype.val '' disk
  have hDisk : IsCompact disk :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hR)
  have hpDisk : p ∈ disk :=
    ⟨0, mem_closedBall_self hr.le, hInv⟩
  let U : Opens W := ⟨diskWᶜ, (hDisk.image continuous_subtype_val).isClosed.isOpen_compl⟩
  have hBoundary (x : P) : C.zeroSection x ∈ U := by
    intro hx
    obtain ⟨y, _, hy⟩ := (show C.zeroSection x ∈ diskW from hx)
    have hi : C.zeroSection x ∈ (A d).interior W := hy ▸ y.property
    have hb := C.zeroSection_mem_boundary x
    rw [← (A d).compl_boundary] at hi
    exact hi hb
  obtain ⟨C', hMark, hShrink⟩ := C.exists_shrink_into_open U hBoundary
  obtain ⟨s, D, hs, hD, hTailD, hSections⟩ :=
    exists_properCylindricalEnd_with_section_homotopy_of_smoothHalfSpaceCollar C'.identify C'.zero_mem
  have hKeep : D.region ≤ Y := by
    intro x hx hxp
    have hn := hShrink (hD hx)
    have he : x = p := hxp
    exact hn ⟨p, hpDisk, congrArg Subtype.val he.symm⟩
  let D' := D.restrictAmbient Y hKeep
  obtain ⟨F, hF, hTailF⟩ := exists_properCylindricalEnd_at_puncture c
    (centeredEuclideanManifoldChart_contMDiffOn p)
    (centeredEuclideanManifoldChart_symm_contMDiffOn p) hp h₀ hr hR
  refine ⟨D', F, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hx hy
    have hDx : x.val ∈ D.region := hx
    obtain ⟨y, hy, he⟩ := hF hy
    exact hShrink (hD hDx) ⟨x.val, ⟨y, ball_subset_closedBall hy, he⟩, rfl⟩
  · intro t ht
    let L := smoothHalfSpaceCollarStrip C'.identify (Iio (s * Real.exp (-t)))
    let B := c.symm '' ball 0 (r * Real.exp (-t))
    let B' : Set W := Subtype.val '' B
    let K := (L ∪ B')ᶜ
    have hBall : ball (0 : Euc (d + 1)) (r * Real.exp (-t)) ⊆ c.target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))))).trans hR
    have hB : IsOpen B := by
      rw [show B = c.symm '' (c.target ∩ ball 0 (r * Real.exp (-t))) from
        congrArg (fun S => c.symm '' S) (inter_eq_right.mpr hBall).symm]
      exact c.symm.isOpen_image_source_inter isOpen_ball
    have hB' : IsOpen B' := (manifoldInteriorOpen (A d) (M := W)).isOpen.isOpenMap_subtype_val B hB
    have hK : IsCompact K :=
      ((isOpen_smoothHalfSpaceCollarStrip _ isOpen_Iio).union hB').isClosed_compl.isCompact
    have hBoundaryL : (A d).boundary W ⊆ L := by
      intro x hx
      obtain ⟨z, rfl⟩ := hCover hx
      rw [← hMark]
      refine ⟨C'.identify (z, ⟨0, C'.zero_mem⟩), ⟨(z, ⟨0, C'.zero_mem⟩), ?_, rfl⟩, rfl⟩
      exact mul_pos hs (Real.exp_pos _)
    have hpB : p ∈ B := ⟨0, mem_ball_self (mul_pos hr (Real.exp_pos _)), hInv⟩
    have hKX : K ⊆ (A d).interior W := by
      intro x hx
      rw [← (A d).compl_boundary]
      exact fun hb => hx (Or.inl (hBoundaryL hb))
    have hKY : (Subtype.val : X → W) ⁻¹' K ⊆ range (Subtype.val : Y → X) := by
      intro x hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      intro he
      have hxp : x = p := he
      exact hx (Or.inr ⟨p, hpB, congrArg Subtype.val hxp.symm⟩)
    have hTailD' : D'.openTail t = (Subtype.val : Y → X) ⁻¹' ((Subtype.val : X → W) ⁻¹' L) :=
      (D.restrictAmbient_openTail Y hKeep t).trans (congrArg (fun S => Subtype.val ⁻¹' S) (hTailD t ht))
    have hTailF' : F.openTail t = (Subtype.val : Y → X) ⁻¹' ((Subtype.val : X → W) ⁻¹' B') := by
      rw [hTailF t ht]
      congr 1
      exact (preimage_image_eq B Subtype.val_injective).symm
    rw [hTailD', hTailF', ← preimage_union, ← preimage_union, ← preimage_compl, ← preimage_compl]
    exact IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_preimage_manifoldInterior (A d) hK hKX) hKY
  · intro t
    obtain ⟨G, hStart, hEnd⟩ := hSections t
    let incl (x : C'.region) : puncturedManifoldOpen p.val :=
      ⟨x.val, fun he => hShrink x.property ⟨p, hpDisk, he.symm⟩⟩
    let G' : C(↥unitInterval × P, puncturedManifoldOpen p.val) :=
      ⟨incl ∘ G, (continuous_subtype_val.subtype_mk _).comp G.continuous⟩
    refine ⟨G', ?_, ?_⟩
    · intro z
      change (G (0, z)).val = C.zeroSection z
      rw [hStart, ← hMark]
      rfl
    · intro z
      change (G (1, z)).val = (D.identify (z, t)).val.val
      exact hEnd z

/-- The punctured interior has two disjoint cylindrical ends,
one along the boundary marking and one along a round sphere.
The complement of any pair of positive-time open tails is compact. -/
theorem exists_cylindrical_ends_of_punctured_smooth_filling
    (C : SmoothMarkedBoundaryCollar I (A d) P W)
    (hCover : (A d).boundary W ⊆ range C.zeroSection)
    (p : Interior d W) :
    let := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (C₀ : ProperCylindricalEnd (d := d) I P (puncturedManifoldOpen p))
      (C₁ : ProperCylindricalEnd (d := d) (𝓡 d)
        (sphere (0 : Euc (d + 1)) 1) (puncturedManifoldOpen p)),
      Disjoint (C₀.region : Set (puncturedManifoldOpen p)) C₁.region ∧
      ∀ t : ℝ, 0 < t → IsCompact (C₀.openTail t ∪ C₁.openTail t)ᶜ := by
  obtain ⟨C₀, C₁, hDisj, hCompact, _⟩ := exists_marked_cylindrical_ends_of_punctured_smooth_filling C hCover p
  exact ⟨C₀, C₁, hDisj, hCompact⟩

set_option maxHeartbeats 7600000 in
/-- A punctured compact filling admits a proper Morse height
with full boundary and round sphere level collars. -/
theorem exists_morse_height_of_punctured_smooth_filling
    (C : SmoothMarkedBoundaryCollar I (A d) P W)
    (hCover : (A d).boundary W ⊆ range C.zeroSection)
    (p : Interior d W) :
    let := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a b : ℝ), ContMDiff (J (d + 1)) R ∞ f ∧ a < b ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I (P := P) f a) ∧
      Nonempty (HeightProductCollar (J (d + 1)) (𝓡 d) (P := sphere (0 : Euc (d + 1)) 1) f b) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      ∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det := by
  let := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
  let := halfSpaceInteriorReal_isManifold (d := d) (W := W)
  let Y := puncturedManifoldOpen p
  let : SecondCountableTopology (EuclideanHalfSpace (d + 1)) := (A d).secondCountableTopology
  let : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (d + 1)) W
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (V (d + 1)) Y
  let : SigmaCompactSpace Y := inferInstance
  let : MetrizableSpace Y := Manifold.metrizableSpace (J (d + 1)) Y
  obtain ⟨C₀, C₁, hDisj, hCompact⟩ := exists_cylindrical_ends_of_punctured_smooth_filling C hCover p
  exact exists_proper_twoEnded_morse_height_with_level_collars C₀ C₁ hDisj hCompact

end

end Uniruledness.AbelianCover
