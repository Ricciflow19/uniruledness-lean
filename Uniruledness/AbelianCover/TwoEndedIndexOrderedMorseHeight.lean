import Uniruledness.AbelianCover.TwoEndedMorseHeightLevelCollars
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! A two-ended Morse height can be ordered by index while
keeping its product collars and signed time on sufficiently
far-out parts of both cylinders. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
  [IsManifold (J (d + 1)) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M] [ConnectedSpace M]
variable {E H P E' H' P' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace P'] [ChartedSpace H' P']
variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}

set_option maxHeartbeats 6500000 in
/-- The two-ended height admits an ordering of its critical
values by index and complete product collars delimiting a
compact core of the cylinders. -/
theorem exists_proper_twoEnded_index_ordered_morse_height_with_full_lower_collar
    (C : ProperCylindricalEnd (d := d) I P M) (D : ProperCylindricalEnd (d := d) I' P' M)
    (hDisj : Disjoint (C.region : Set M) D.region)
    (hCompact : ∀ t : ℝ, 0 < t → IsCompact (C.openTail t ∪ D.openTail t)ᶜ) :
    ∃ (f : M → ℝ) (a b : ℝ), ContMDiff (J (d + 1)) R ∞ f ∧ a < b ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      ∃ (ha : 0 < -a) (hb : 0 < b)
        (L : HeightProductCollar (J (d + 1)) I (P := P) f a)
        (U : HeightProductCollar (J (d + 1)) I' (P := P') f b),
      L.CoversLowerSublevel ∧ f ⁻¹' Icc a b = (C.openTail (-a) ∪ D.openTail b)ᶜ ∧
      (∀ p, (L.identify (p, ⟨a, L.level_mem⟩)).val = (C.identify (p, ⟨-a, ha⟩)).val) ∧
      (∀ p, (U.identify (p, ⟨b, U.level_mem⟩)).val = (D.identify (p, ⟨b, hb⟩)).val) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      (∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det) ∧
      ∀ p q, mfderiv (J (d + 1)) R f p = 0 → mfderiv (J (d + 1)) R f q = 0 → f p < f q →
        morseCriticalIndex (I := Fin (d + 1)) f p ≤ morseCriticalIndex (I := Fin (d + 1)) f q := by
  obtain ⟨f, hf, hBand, hLo, hHi, hFin, hDistinct, hHess⟩ := exists_proper_twoEnded_morse_height C D hDisj hCompact
  obtain ⟨g, hg, hBands, ⟨K, hK, hOff⟩, hCrit, hDistinctG, hHessG, hOrder⟩ :=
    exists_properMorse_critical_values_ordered_by_index f hf hBand hFin hDistinct hHess
  have hMorse (x : M) (hx : mfderiv (J (d + 1)) R g x = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) g x) 0).det := by
    have he : x ∈ {y | mfderiv (J (d + 1)) R f y = 0} := hCrit ▸ hx
    rw [hHessG x he]
    exact hHess x he
  have hFK := hK.image hf.continuous
  obtain ⟨l, hl⟩ := hFK.bddBelow
  obtain ⟨u, hu⟩ := hFK.bddAbove
  let t := max 3 (max (-l + 1) (u + 1))
  have ht₃ : 3 ≤ t := le_max_left _ _
  have ht : 0 < t := (by norm_num : (0 : ℝ) < 3).trans_le ht₃
  have htl : -l + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htu : u + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hLoG (x : C.region) (hx : t ≤ C.time x) : g x.val = -C.time x := by
    have he := hLo x (ht₃.trans hx)
    have hX : x.val ∈ Kᶜ := by
      intro hxK
      have hxL := hl (mem_image_of_mem f hxK)
      rw [he] at hxL
      linarith
    exact (hOff hX).trans he
  have hHiG (x : D.region) (hx : t ≤ D.time x) : g x.val = D.time x := by
    have he := hHi x (ht₃.trans hx)
    have hX : x.val ∈ Kᶜ := by
      intro hxK
      have hxU := hu (mem_image_of_mem f hxK)
      rw [he] at hxU
      linarith
    exact (hOff hX).trans he
  obtain ⟨a, b, ha, hb, L, U, hab, hL, hCore, hLower, hUpper⟩ :=
    exists_core_levels_with_full_lower_collar_of_signed_cylinder_time C D hCompact g hg.continuous ht hLoG hHiG
  exact ⟨g, a, b, hg, hab, hBands, ha, hb, L, U, hL, hCore, hLower, hUpper,
    hCrit.symm ▸ hFin, hDistinctG, hMorse, hOrder⟩


/-- Order the critical values by index while keeping the
two cylindrical ends and their collared core levels. -/
theorem exists_proper_twoEnded_index_ordered_morse_height_with_core_levels
    (C : ProperCylindricalEnd (d := d) I P M) (D : ProperCylindricalEnd (d := d) I' P' M)
    (hDisj : Disjoint (C.region : Set M) D.region)
    (hCompact : ∀ t : ℝ, 0 < t → IsCompact (C.openTail t ∪ D.openTail t)ᶜ) :
    ∃ (f : M → ℝ) (a b : ℝ), ContMDiff (J (d + 1)) R ∞ f ∧ a < b ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      ∃ (ha : 0 < -a) (hb : 0 < b)
        (L : HeightProductCollar (J (d + 1)) I (P := P) f a)
        (U : HeightProductCollar (J (d + 1)) I' (P := P') f b),
      f ⁻¹' Icc a b = (C.openTail (-a) ∪ D.openTail b)ᶜ ∧
      (∀ p, (L.identify (p, ⟨a, L.level_mem⟩)).val = (C.identify (p, ⟨-a, ha⟩)).val) ∧
      (∀ p, (U.identify (p, ⟨b, U.level_mem⟩)).val = (D.identify (p, ⟨b, hb⟩)).val) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      (∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det) ∧
      ∀ p q, mfderiv (J (d + 1)) R f p = 0 → mfderiv (J (d + 1)) R f q = 0 → f p < f q →
        morseCriticalIndex (I := Fin (d + 1)) f p ≤ morseCriticalIndex (I := Fin (d + 1)) f q := by
  obtain ⟨f, a, b, hf, hab, hBand, ha, hb, L, U, _, hCore, hLower, hUpper, hFin, hInj, hMorse, hOrder⟩ :=
    exists_proper_twoEnded_index_ordered_morse_height_with_full_lower_collar C D hDisj hCompact
  exact ⟨f, a, b, hf, hab, hBand, ha, hb, L, U, hCore, hLower, hUpper, hFin, hInj, hMorse, hOrder⟩

end

end Uniruledness.AbelianCover
