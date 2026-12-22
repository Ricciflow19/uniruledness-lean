import Uniruledness.AbelianCover.DecreasingMorseTubeCancellation
import Uniruledness.AbelianCover.TruncatedExtendedMorseTubeHeight
import Uniruledness.AbelianCover.CompactSeparableMorseTube

/-! Cancellation in a uniform-width extended tube under
a bound on the original difference of critical heights. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ
private abbrev J := Model (ℝ × (E × V))

set_option maxHeartbeats 5100000 in
/-- A uniform separable tube with sufficient squared radius
relative to the original critical height gap allows compactly
supported cancellation of the two critical points. -/
theorem exists_cancel_extended_morse_tube_of_small_critical_height_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (Model D) R ∞ f →
      ∀ (p q : M), f p < f q →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ T T.source →
      ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ T.symm T.target →
      ∀ l u ρ : ℝ, l < 0 → 1 < u → 0 < ρ →
      Icc l u ×ˢ ball (0 : E × V) ρ ⊆ T.source →
      C * (f q - f p) < ρ ^ 2 →
      T (0, 0) = p → T (1, 0) = q →
      {y ∈ T.target | mfderiv (Model D) R f y = 0} = {p, q} →
      let H := extendedConnectingOrbitHeight (f p) (f q) 1
      f q < H l → H u < f p → (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) →
      ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧
        (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ) ∧
        {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ {p, q} := by
  obtain ⟨C, hC, hCancel⟩ :=
    exists_cancel_separable_morse_tube_of_decreasing_ends (E := E) (V := V) (D := D) (M := M)
  refine ⟨C, hC, ?_⟩
  intro f hf p q hpq T hT hTi l u ρ hl hu hρ hDomain hGap hp hq hCrit
  dsimp only
  intro hL hU hProfile
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  let r := (C * (f q - f p) + ρ ^ 2) / 2
  have hr : 0 < r := half_pos (add_pos (mul_pos hC (sub_pos.mpr hpq)) (sq_pos_of_pos hρ))
  have hrρ : r < ρ ^ 2 := by dsimp [r]; linarith
  have hGapR : f q - f p < r / C := (lt_div_iff₀ hC).2 (by dsimp [r]; linarith [hGap])
  let η := min ((H l - f q) / 2) (min ((f p - H u) / 2) ((r / C - (f q - f p)) / 4))
  have hη : 0 < η :=
    lt_min (half_pos (sub_pos.mpr hL)) (lt_min (half_pos (sub_pos.mpr hU))
      (div_pos (sub_pos.mpr hGapR) (by norm_num)))
  have hηL : η ≤ (H l - f q) / 2 := min_le_left _ _
  have hηU : η ≤ (f p - H u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηR : η ≤ (r / C - (f q - f p)) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hL' : f q + η < H l := by change f q < H l at hL; linarith
  have hU' : H u < f p - η := by change H u < f p at hU; linarith
  obtain ⟨l', hl', u', hu', hLval, hUval, hRange⟩ :=
    exists_truncated_extended_morse_height_interval hpq zero_le_one hl hu hη hL' hU'
  have hlu' : l' < u' := hl'.2.trans (zero_lt_one.trans hu'.1)
  let A := Icc l' u' ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r}
  have hSub : A ⊆ T.source :=
    (prod_mono (Icc_subset_Icc hl'.1.le hu'.2.le) (morse_transverse_disk_subset_product_ball hρ hrρ)).trans hDomain
  have hOrder : H u' < H l' := by change H l' = f q + η at hLval; change H u' = f p - η at hUval; linarith
  have hRangeGap : f q + η - (f p - η) < r / C := by linarith
  obtain ⟨g, hg, hFixed, hRemoved⟩ :=
    hCancel f hf T hT hTi l' u' r hlu' hr hSub H (contDiff_extendedConnectingOrbitHeight hpq.le 1)
      hProfile hOrder (deriv_extendedConnectingOrbitHeight_neg hpq (Or.inl hl'.2))
      (deriv_extendedConnectingOrbitHeight_neg hpq (Or.inr hu'.1))
      (f p - η) (f q + η) hRangeGap (fun _ ht => hRange ht)
  let K := T '' A
  have hKT : K ⊆ T.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.map_source (hSub hz)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_morse_transverse_disk r)).image_of_continuousOn
      (T.continuousOn.mono hSub)
  have hRad₀ : morseTransverseRadiusSq (0 : E × V) ≤ r := by
    simpa [morseTransverseRadiusSq] using hr.le
  have hpK : p ∈ K := ⟨(0, 0), ⟨⟨hl'.2.le, (zero_le_one.trans hu'.1.le)⟩, hRad₀⟩, hp⟩
  have hqK : q ∈ K := ⟨(1, 0), ⟨⟨hl'.2.le.trans zero_le_one, hu'.1.le⟩, hRad₀⟩, hq⟩
  refine ⟨g, hg, ⟨K, hKT, hK, hFixed⟩, hRemoved.trans ?_⟩
  ext x
  change (mfderiv (Model D) R f x = 0 ∧ x ∉ K) ↔
    (mfderiv (Model D) R f x = 0 ∧ x ∉ ({p, q} : Set M))
  constructor
  · rintro ⟨hx, hxK⟩
    exact ⟨hx, fun he => by
      rcases mem_insert_iff.mp he with rfl | he
      · exact hxK hpK
      · rw [mem_singleton_iff] at he
        exact hxK (he.symm ▸ hqK)⟩
  · rintro ⟨hx, hxP⟩
    exact ⟨hx, fun hxK => hxP (hCrit ▸ (show x ∈ {y ∈ T.target | mfderiv (Model D) R f y = 0}
      from ⟨hKT hxK, hx⟩))⟩

end

end Uniruledness.AbelianCover
