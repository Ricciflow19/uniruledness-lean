import Uniruledness.AbelianCover.MorseLoweredSublevelRetraction
import Uniruledness.AbelianCover.RegularSublevelDeformationRetraction
import Uniruledness.AbelianCover.StrongDeformationRetractionComposition

/-! Crossing an isolated nondegenerate critical value adds
the negative disk to the homotopy type of the lower sublevel. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option maxHeartbeats 12500000 in
/-- Across a single critical point with a quadratic Morse chart,
an upper sublevel strongly deformation retracts onto the lower
sublevel and the chart's negative disk attached at its boundary. -/
theorem exists_morse_singleCritical_sublevel_deformation_retraction
    {f : M → ℝ} (hf : ContMDiff (Model F) (Model ℝ) ∞ f)
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model F) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {ε : ℝ} (hε : 0 < ε) (hCompact : IsCompact (f ⁻¹' Icc (f p - ε) (f p + ε)))
    (hCrit : ∀ x, f x ∈ Icc (f p - ε) (f p + ε) →
      mfderiv (Model F) (Model ℝ) f x = 0 → x = p) :
    ∃ a ∈ Ioo (0 : ℝ) ε, ∃ b ∈ Ioo (0 : ℝ) ε,
      {z : E × V | ‖z.1‖ ^ 2 ≤ a ∧ z.2 = 0} ⊆ c.target ∧
      let U := f ⁻¹' Iic (f p + b)
      let K := f ⁻¹' Iic (f p - a) ∪ morseChartNegativeDisk c a
      ∃ hKU : K ⊆ U,
        let j : C(K, U) := ⟨fun x => ⟨x.val, hKU x.property⟩, continuous_subtype_val.subtype_mk _⟩
        ∃ s : C(U, K), (ContinuousMap.id U).HomotopicRel (j.comp s) (Subtype.val ⁻¹' K) := by
  classical
  have hT : (0 : E × V) ∈ c.target := h₀ ▸ c.map_source hp
  obtain ⟨δ, hδ, hδT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds hT)
  let r := min (δ ^ 2) (ε / 4)
  have hr₀ : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r ≤ ε / 4 := min_le_right _ _
  have hrT : {z | morseSublevelRadiusSq z ≤ r} ⊆ c.target := by
    intro z hz
    apply hδT
    apply mem_closedBall_zero_iff.mpr
    apply norm_prod_le_iff.mpr
    have he : ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 ≤ δ ^ 2 :=
      (show morseSublevelRadiusSq z ≤ r from hz).trans (min_le_left _ _)
    rw [← Real.sqrt_sq hδ.le]
    constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  obtain ⟨μ, hμ, hμPos, hμ₀, hSupp, hμ'⟩ := exists_morseSublevelCutoff hr₀
  let a := min (r / 2) (μ 0 / 4)
  let b := ε / 2
  let l := f p - 2 * a
  let u := f p + 3 * ε / 4
  have ha₀ : 0 < a := lt_min (by positivity) (by positivity)
  have har : a ≤ r := (min_le_left _ _).trans (by linarith)
  have ham : a ≤ μ 0 / 4 := min_le_right _ _
  have haε : a ≤ ε / 8 := (min_le_left _ _).trans (by linarith)
  have hal : f p - a ∈ Ioo l u := ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  have hbu : f p + b ∈ Ioo l u := ⟨by dsimp [l, b]; linarith, by dsimp [u, b]; linarith⟩
  have hab : f p - a ≤ f p + b := by dsimp [b]; linarith
  have hInOld : Icc l u ⊆ Icc (f p - ε) (f p + ε) := by
    apply Icc_subset_Icc
    · dsimp [l]
      linarith
    · dsimp [u]
      linarith
  let g := morseChartLoweredHeight f c μ
  let D := morseChartLoweringDisk c r
  obtain ⟨hg, hGerm, hCritChart, hOff⟩ :=
    morseChartLoweredHeight_spec hf c hc hci hp h₀ hQ hrT hμ hSupp hμ'
  have hGle (x : M) : g x ≤ f x := by
    by_cases hs : x ∈ c.source
    · simp only [g, morseChartLoweredHeight, ite_eq_left hs]
      exact sub_le_self _ (hμ₀ _)
    · simp [g, morseChartLoweredHeight, hs]
  have hpLow : g p < l := by
    rw [show g p = f p + loweredQuadraticMorse μ (c p) from hGerm p hp, h₀]
    change f p + (quadraticMorseFunction (0 : E × V) - μ (morseSublevelRadiusSq (0 : E × V))) < l
    simp only [quadraticMorseFunction, morseSublevelRadiusSq, Prod.fst_zero, Prod.snd_zero,
      norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, sub_zero, zero_sub]
    dsimp [l]
    linarith
  have hGCompact : IsCompact (g ⁻¹' Icc l u) := by
    apply (hCompact.union (isCompact_morseChartLoweringDisk c hrT)).of_isClosed_subset
      (isClosed_Icc.preimage hg.continuous)
    intro x hx
    by_cases hD : x ∈ D
    · exact Or.inr hD
    · have hx' : morseChartLoweredHeight f c μ x ∈ Icc l u := hx
      rw [(hOff x hD).1] at hx'
      exact Or.inl (hInOld hx')
  have hRegular (x : M) (hx : g x ∈ Icc l u) : mfderiv (Model F) (Model ℝ) g x ≠ 0 := by
    intro he
    by_cases hs : x ∈ c.source
    · have hxp := (hCritChart x hs).mp he
      rw [hxp] at hx
      exact (not_le_of_gt hpLow) hx.1
    · have hxD : x ∉ D := fun hx' => hs (morseChartLoweringDisk_subset_source c hrT hx')
      have hoff := hOff x hxD
      change g x = f x ∧ mfderiv (Model F) (Model ℝ) g x = mfderiv (Model F) (Model ℝ) f x at hoff
      rw [hoff.1] at hx
      rw [hoff.2] at he
      exact hs (hCrit x (hInOld hx) he ▸ hp)
  let U := g ⁻¹' Iic (f p + b)
  let Y := g ⁻¹' Iic (f p - a)
  let K := f ⁻¹' Iic (f p - a) ∪ morseChartNegativeDisk c a
  obtain ⟨R, hR⟩ := exists_compactRegularBand_sublevel_deformation_retraction g hg hal hbu hab
    hGCompact hRegular
  obtain ⟨hKY, S₀, hS₀⟩ :=
    exists_morseLoweredSublevel_deformation_retraction f c (f p) hQ har hrT (hμ.differentiable (by simp))
      hμ₀ hSupp hμ' (show a ≤ μ 0 by linarith)
  let j : C(Y, U) := ⟨fun x => ⟨x.val, x.property.trans hab⟩, continuous_subtype_val.subtype_mk _⟩
  let i : C(K, Y) := ⟨fun x => ⟨x.val, hKY x.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : Injective j := fun _ _ he => Subtype.ext (congrArg (fun x : U => x.val) he)
  have hRangeJ : range j = Subtype.val ⁻¹' Y := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hRangeI : range i = Subtype.val ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hRange : range (j.comp i) = Subtype.val ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hRU : (ContinuousMap.id U).HomotopicRel (j.comp R) (range j) := hRangeJ.symm ▸ hR
  have hSY : (ContinuousMap.id Y).HomotopicRel (i.comp S₀) (range i) := hRangeI.symm ▸ hS₀
  have hComp := hRange ▸ homotopicRel_comp_strong_deformation_retractions j hj i R S₀ hRU hSY
  have hUeq : U = f ⁻¹' Iic (f p + b) := by
    ext x
    change g x ≤ f p + b ↔ f x ≤ f p + b
    refine ⟨fun hx => ?_, fun hx => (hGle x).trans hx⟩
    by_cases hD : x ∈ D
    · obtain ⟨z, hz, rfl⟩ := hD
      have hT := hrT hz
      rw [hQ _ (c.map_target hT), c.right_inv hT]
      change ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 ≤ r at hz
      change f p + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2) ≤ f p + b
      dsimp [b]
      linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    · exact (hOff x hD).1 ▸ hx
  refine ⟨a, ⟨ha₀, by linarith⟩, b, ⟨by dsimp [b]; positivity, by dsimp [b]; linarith⟩, ?_, ?_⟩
  · intro z hz
    apply hrT
    change morseSublevelRadiusSq z ≤ r
    simpa [morseSublevelRadiusSq, hz.2] using hz.1.trans har
  let Claim (T : Set M) : Prop :=
    ∃ hKT : K ⊆ T,
      let J : C(K, T) := ⟨fun x => ⟨x.val, hKT x.property⟩, continuous_subtype_val.subtype_mk _⟩
      ∃ s : C(T, K), (ContinuousMap.id T).HomotopicRel (J.comp s) (Subtype.val ⁻¹' K)
  have hClaim : Claim U := ⟨hKY.trans (fun _ hx => hx.trans hab), S₀.comp R, hComp⟩
  exact hUeq ▸ hClaim

end

end Uniruledness.AbelianCover
