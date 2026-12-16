import Uniruledness.AbelianCover.HeightChartInterpolation

/-! Glue the regular portions of two tube coordinate
systems which use actual height and the same central orbit. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 4900000 in
/-- The regular height coordinates can be joined through
an overlap where their normal derivative interpolates
through invertible maps. On the two ends the interpolation
agrees exactly with the given charts. -/
theorem exists_adjacent_height_tube_interpolation
    (f : M → ℝ) (T₀ T₁ : OpenPartialHomeomorph (ℝ × V) M)
    (hT₀ : ContMDiffOn (J (V := V)) (Model E) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model E) (J (V := V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (J (V := V)) (Model E) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model E) (J (V := V)) ∞ T₁.symm T₁.target)
    (hHeight₀ : ∀ z ∈ T₀.source, f (T₀ z) = z.1)
    (hHeight₁ : ∀ z ∈ T₁.source, f (T₁ z) = z.1)
    {K : Set ℝ} (hK : IsCompact K)
    (hCenter : ∀ t ∈ K, ∀ᶠ s in 𝓝 t, (s, 0) ∈ T₀.source ∧
      (s, 0) ∈ T₁.source ∧ T₀ (s, 0) = T₁ (s, 0))
    (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α)
    (hNormal : ∀ t ∈ K, Injective (fun v : V =>
      (1 - α t) • v + α t • fderiv ℝ (fun w : V => (T₁.symm (T₀ (t, w))).2) 0 v)) :
    ∃ (r : ℝ) (W : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
      0 < r ∧ IsOpen W ∧ K ⊆ W ∧ S.source = W ×ˢ ball 0 r ∧
      ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = z.1) ∧
      (∀ t ∈ K, S (t, 0) = T₀ (t, 0)) ∧
      ∀ z ∈ S.source, (α z.1 = 0 → S z = T₁ z) ∧ (α z.1 = 1 → S z = T₀ z) := by
  let L := T₀.trans T₁.symm
  let V₀ (z : ℝ × V) := (L z).2
  have hL : ContMDiffOn (J (V := V)) (J (V := V)) ∞ L L.source :=
    hTi₁.comp (hT₀.mono inter_subset_left) inter_subset_right
  have hV₀ : ContMDiffOn (J (V := V)) (Model V) ∞ V₀ L.source :=
    contMDiff_snd.comp_contMDiffOn hL
  have hLZero (t : ℝ) (ht : t ∈ K) : ∀ᶠ s in 𝓝 t, L (s, 0) = (s, 0) := by
    filter_upwards [hCenter t ht] with s hs
    change T₁.symm (T₀ (s, 0)) = (s, 0)
    rw [hs.2.2, T₁.left_inv hs.2.1]
  have hKL : K ×ˢ ({0} : Set V) ⊆ L.source := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    change v = 0 at hv
    subst v
    obtain ⟨ht₀, ht₁, heq⟩ := (hCenter t ht).self_of_nhds
    refine ⟨ht₀, ?_⟩
    change T₀ (t, 0) ∈ T₁.target
    rw [heq]
    exact T₁.map_source ht₁
  obtain ⟨ρ, U, R, hρ, hU, hKU, hRS, hRL, hR, hRi, hREq, _⟩ :=
    exists_height_preserving_chart_interpolation V₀ L.open_source hV₀ hK hKL
      (fun t ht => (hLZero t ht).mono (fun s hs => congrArg Prod.snd hs)) α hα hNormal
  let S₀ := R.trans T₁
  have hS₀ : ContMDiffOn (J (V := V)) (Model E) ∞ S₀ S₀.source :=
    hT₁.comp (hR.mono inter_subset_left) inter_subset_right
  have hS₀i : ContMDiffOn (Model E) (J (V := V)) ∞ S₀.symm S₀.target :=
    hRi.comp (hTi₁.mono inter_subset_left) inter_subset_right
  have hKSrc : K ×ˢ ({0} : Set V) ⊆ S₀.source := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    change v = 0 at hv
    subst v
    have hRIn : (t, (0 : V)) ∈ R.source := hRS.symm ▸ ⟨hKU ht, mem_ball_self hρ⟩
    refine ⟨hRIn, ?_⟩
    change R (t, 0) ∈ T₁.source
    rw [hREq]
    have hZero : V₀ (t, 0) = 0 := congrArg Prod.snd ((hLZero t ht).self_of_nhds)
    simp only [hZero, smul_zero, add_zero]
    exact (hCenter t ht).self_of_nhds.2.1
  obtain ⟨W, B, hW, hB, hKW, h₀B, hWB⟩ :=
    generalized_tube_lemma hK isCompact_singleton S₀.open_source hKSrc
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀B (mem_singleton (0 : V))))
  let O := W ×ˢ ball (0 : V) r
  let S := S₀.restrOpen O (hW.prod isOpen_ball)
  have hO : O ⊆ S₀.source := (prod_mono Subset.rfl hrB).trans hWB
  have hSS : S.source = O := inter_eq_right.mpr hO
  refine ⟨r, W, S, hr, hW, hKW, hSS, hS₀.mono inter_subset_left, hS₀i.mono inter_subset_left,
    ?_, ?_, ?_⟩
  · intro z hz
    change f (T₁ (R z)) = z.1
    have hz' : z ∈ S₀.source := hz.1
    rw [hHeight₁ (R z) hz'.2, hREq]
  · intro t ht
    have hZero : V₀ (t, 0) = 0 := congrArg Prod.snd ((hLZero t ht).self_of_nhds)
    change T₁ (R (t, 0)) = T₀ (t, 0)
    rw [hREq]
    simpa only [hZero, smul_zero, add_zero] using (hCenter t ht).self_of_nhds.2.2.symm
  · intro z hz
    have hz' : z ∈ S₀.source := hz.1
    have hLIn := hRL hz'.1
    have hPres : (L z).1 = z.1 := by
      have hT₀T₁ : T₁ (L z) = T₀ z := T₁.right_inv hLIn.2
      rw [← hHeight₁ (L z) (T₁.map_target hLIn.2), hT₀T₁, hHeight₀ z hLIn.1]
    constructor
    · intro hα₀
      change T₁ (R z) = T₁ z
      simp only [hREq, hα₀, sub_zero, one_smul, zero_smul, add_zero, Prod.mk.eta]
    · intro hα₁
      change T₁ (R z) = T₀ z
      rw [hREq, hα₁, sub_self, zero_smul, one_smul, zero_add]
      have he : (z.1, V₀ z) = L z := Prod.ext hPres.symm rfl
      rw [he]
      exact T₁.right_inv hLIn.2

end

end Uniruledness.AbelianCover
