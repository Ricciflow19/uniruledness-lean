import Uniruledness.AbelianCover.TwoEndedMorseHeight
import Uniruledness.AbelianCover.MorseBandFromBordism

/-! A sufficiently low and a sufficiently high level of the
two-ended Morse height have complete product collars. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
  [IsManifold (J (d + 1)) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
variable {E H P E' H' P' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace P'] [ChartedSpace H' P']
variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}

set_option maxHeartbeats 6200000 in
/-- The two-ended Morse height has compact bands, regular
cross-sections at the ends, and nondegenerate critical points
with distinct heights. -/
theorem exists_proper_twoEnded_morse_height_with_core_levels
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
      ∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det := by
  obtain ⟨f, hf, hBand, hLo, hHi, hFin, hDistinct, hHess⟩ := exists_proper_twoEnded_morse_height C D hDisj hCompact
  let K := (C.openTail 3 ∪ D.openTail 3)ᶜ
  have hK : IsCompact K := hCompact 3 (by norm_num)
  have hImg := hK.image hf.continuous
  obtain ⟨l, hl⟩ := hImg.bddBelow
  obtain ⟨u, hu⟩ := hImg.bddAbove
  let a := min (-4) (l - 1)
  let b := max 4 (u + 1)
  have ha₀ : a ≤ -4 := min_le_left _ _
  have hb₀ : 4 ≤ b := le_max_left _ _
  have hal : a < l := (min_le_right _ _).trans_lt (by linarith)
  have hub : u < b := (by linarith : u < u + 1).trans_le (le_max_right _ _)
  have hLower (x : M) (hx : f x ≤ a) : x ∈ C.openTail 3 := by
    by_contra hn
    by_cases hD : x ∈ D.openTail 3
    · obtain ⟨z, hz, rfl⟩ := hD
      have hz' : 3 < D.time z := hz
      rw [hHi z hz'.le] at hx
      linarith
    · have hKx : x ∈ K := fun h => h.elim hn hD
      have he := hl (mem_image_of_mem f hKx)
      exact (not_le_of_gt hal) (he.trans hx)
  have hUpper (x : M) (hx : b ≤ f x) : x ∈ D.openTail 3 := by
    by_contra hn
    by_cases hC : x ∈ C.openTail 3
    · obtain ⟨z, hz, rfl⟩ := hC
      have hz' : 3 < C.time z := hz
      rw [hLo z hz'.le] at hx
      linarith
    · have hKx : x ∈ K := fun h => h.elim hC hn
      have he := hu (mem_image_of_mem f hKx)
      exact (not_le_of_gt hub) (hx.trans he)
  have hr : (0 : ℝ) < 3 := by norm_num
  have hs₀ : (-1 : ℝ) * -1 = 1 := by norm_num
  have hs₁ : (1 : ℝ) * 1 = 1 := by norm_num
  let L : HeightProductCollar (J (d + 1)) I (P := P) f a := by
    refine {
      region := ⟨C.openTail 3, C.isOpen_openTail 3⟩
      interval := ProperCylindricalEnd.signedInterval 3 (-1)
      level_mem := ?_
      identify := C.signedTimeCoordinates 3 (-1) hr hs₀
      height_eq := ?_, covers_level := fun x hx => hLower x hx.le }
    · change 3 < -1 * a
      linarith
    · intro p
      let x := C.signedTimeCoordinates 3 (-1) hr hs₀ p
      let y : C.region := ⟨x.val, C.openTail_subset_region 3 x.property⟩
      have hy : C.time y = -1 * p.2.val := C.signedTimeCoordinates_time 3 (-1) hr hs₀ p
      have hp : 3 < -1 * p.2.val := p.2.property
      change f y.val = p.2.val
      rw [hLo y (by linarith), hy]
      ring
  let U : HeightProductCollar (J (d + 1)) I' (P := P') f b := by
    refine {
      region := ⟨D.openTail 3, D.isOpen_openTail 3⟩
      interval := ProperCylindricalEnd.signedInterval 3 1
      level_mem := ?_
      identify := D.signedTimeCoordinates 3 1 hr hs₁
      height_eq := ?_, covers_level := fun x hx => hUpper x hx.ge }
    · change 3 < 1 * b
      linarith
    · intro p
      let x := D.signedTimeCoordinates 3 1 hr hs₁ p
      let y : D.region := ⟨x.val, D.openTail_subset_region 3 x.property⟩
      have hy : D.time y = 1 * p.2.val := D.signedTimeCoordinates_time 3 1 hr hs₁ p
      have hp : 3 < 1 * p.2.val := p.2.property
      change f y.val = p.2.val
      rw [hHi y (by linarith), hy, one_mul]
  have ha : 0 < -a := by linarith
  have hb : 0 < b := by linarith
  have hA (x : M) : x ∈ C.openTail (-a) ↔ f x < a := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have ht : -a < C.time z := hz
      rw [hLo z (by linarith)]
      linarith
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hLower x hx.le
      have ht : 3 < C.time z := hz
      rw [hLo z ht.le] at hx
      exact ⟨z, show -a < C.time z by linarith, rfl⟩
  have hB (x : M) : x ∈ D.openTail b ↔ b < f x := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have ht : b < D.time z := hz
      rw [hHi z (by linarith)]
      exact ht
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hUpper x hx.le
      have ht : 3 < D.time z := hz
      rw [hHi z ht.le] at hx
      exact ⟨z, hx, rfl⟩
  refine ⟨f, a, b, hf, by linarith, hBand, ha, hb, L, U, ?_, ?_, ?_, hFin, hDistinct, hHess⟩
  · ext x
    simp only [mem_preimage, mem_Icc, mem_compl_iff, mem_union, hA, hB, not_or, not_lt]
  · intro p
    change (C.identify (p, ⟨-1 * a, _⟩)).val = (C.identify (p, ⟨-a, ha⟩)).val
    exact congrArg (fun t => (C.identify (p, t)).val) (Subtype.ext (neg_one_mul a))
  · intro p
    change (D.identify (p, ⟨1 * b, _⟩)).val = (D.identify (p, ⟨b, hb⟩)).val
    exact congrArg (fun t => (D.identify (p, t)).val) (Subtype.ext (one_mul b))

/-- The two-ended Morse height has compact bands, regular
cross-sections at the ends, and nondegenerate critical points
with distinct heights. -/
theorem exists_proper_twoEnded_morse_height_with_level_collars
    (C : ProperCylindricalEnd (d := d) I P M) (D : ProperCylindricalEnd (d := d) I' P' M)
    (hDisj : Disjoint (C.region : Set M) D.region)
    (hCompact : ∀ t : ℝ, 0 < t → IsCompact (C.openTail t ∪ D.openTail t)ᶜ) :
    ∃ (f : M → ℝ) (a b : ℝ), ContMDiff (J (d + 1)) R ∞ f ∧ a < b ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I (P := P) f a) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I' (P := P') f b) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      ∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det := by
  obtain ⟨f, a, b, hf, hab, hBand, _, _, L, U, _, _, _, hFin, hDistinct, hHess⟩ :=
    exists_proper_twoEnded_morse_height_with_core_levels C D hDisj hCompact
  exact ⟨f, a, b, hf, hab, hBand, ⟨L⟩, ⟨U⟩, hFin, hDistinct, hHess⟩

end

end Uniruledness.AbelianCover
