import Uniruledness.AbelianCover.FullLowerHeightCollarRetraction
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
omit [IsManifold (J (d + 1)) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M] in
/-- A height agreeing with signed cylinder time on both
tails admits full level collars and a compact core between
them. The core is the complement of the corresponding
open tails. -/
theorem exists_core_levels_with_full_lower_collar_of_signed_cylinder_time
    (C : ProperCylindricalEnd (d := d) I P M) (D : ProperCylindricalEnd (d := d) I' P' M)
    (hCompact : ∀ t : ℝ, 0 < t → IsCompact (C.openTail t ∪ D.openTail t)ᶜ)
    (f : M → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hLo : ∀ x : C.region, t ≤ C.time x → f x.val = -C.time x)
    (hHi : ∀ x : D.region, t ≤ D.time x → f x.val = D.time x) :
    ∃ (a b : ℝ) (ha : 0 < -a) (hb : 0 < b)
        (L : HeightProductCollar (J (d + 1)) I (P := P) f a)
        (U : HeightProductCollar (J (d + 1)) I' (P := P') f b),
      a < b ∧ L.CoversLowerSublevel ∧ f ⁻¹' Icc a b = (C.openTail (-a) ∪ D.openTail b)ᶜ ∧
      (∀ p, (L.identify (p, ⟨a, L.level_mem⟩)).val = (C.identify (p, ⟨-a, ha⟩)).val) ∧
      ∀ p, (U.identify (p, ⟨b, U.level_mem⟩)).val = (D.identify (p, ⟨b, hb⟩)).val := by
  let K := (C.openTail t ∪ D.openTail t)ᶜ
  have hK : IsCompact K := hCompact t ht
  have hImg := hK.image hf
  obtain ⟨l, hl⟩ := hImg.bddBelow
  obtain ⟨u, hu⟩ := hImg.bddAbove
  let a := min (-(t + 1)) (l - 1)
  let b := max (t + 1) (u + 1)
  have ha₀ : a ≤ -(t + 1) := min_le_left _ _
  have hb₀ : t + 1 ≤ b := le_max_left _ _
  have hal : a < l := (min_le_right _ _).trans_lt (by linarith)
  have hub : u < b := (by linarith : u < u + 1).trans_le (le_max_right _ _)
  have hLower (x : M) (hx : f x ≤ a) : x ∈ C.openTail t := by
    by_contra hn
    by_cases hD : x ∈ D.openTail t
    · obtain ⟨z, hz, rfl⟩ := hD
      have hz' : t < D.time z := hz
      rw [hHi z hz'.le] at hx
      linarith
    · have hKx : x ∈ K := fun h => h.elim hn hD
      have he := hl (mem_image_of_mem f hKx)
      exact (not_le_of_gt hal) (he.trans hx)
  have hUpper (x : M) (hx : b ≤ f x) : x ∈ D.openTail t := by
    by_contra hn
    by_cases hC : x ∈ C.openTail t
    · obtain ⟨z, hz, rfl⟩ := hC
      have hz' : t < C.time z := hz
      rw [hLo z hz'.le] at hx
      linarith
    · have hKx : x ∈ K := fun h => h.elim hC hn
      have he := hu (mem_image_of_mem f hKx)
      exact (not_le_of_gt hub) (hx.trans he)
  have hs₀ : (-1 : ℝ) * -1 = 1 := by norm_num
  have hs₁ : (1 : ℝ) * 1 = 1 := by norm_num
  let L : HeightProductCollar (J (d + 1)) I (P := P) f a := by
    refine {
      region := ⟨C.openTail t, C.isOpen_openTail t⟩
      interval := ProperCylindricalEnd.signedInterval t (-1)
      level_mem := ?_
      identify := C.signedTimeCoordinates t (-1) ht hs₀
      height_eq := ?_, covers_level := fun x hx => hLower x hx.le }
    · change t < -1 * a
      linarith
    · intro p
      let x := C.signedTimeCoordinates t (-1) ht hs₀ p
      let y : C.region := ⟨x.val, C.openTail_subset_region t x.property⟩
      have hy : C.time y = -1 * p.2.val := C.signedTimeCoordinates_time t (-1) ht hs₀ p
      have hp : t < -1 * p.2.val := p.2.property
      change f y.val = p.2.val
      rw [hLo y (by linarith), hy]
      ring
  let U : HeightProductCollar (J (d + 1)) I' (P := P') f b := by
    refine {
      region := ⟨D.openTail t, D.isOpen_openTail t⟩
      interval := ProperCylindricalEnd.signedInterval t 1
      level_mem := ?_
      identify := D.signedTimeCoordinates t 1 ht hs₁
      height_eq := ?_, covers_level := fun x hx => hUpper x hx.ge }
    · change t < 1 * b
      linarith
    · intro p
      let x := D.signedTimeCoordinates t 1 ht hs₁ p
      let y : D.region := ⟨x.val, D.openTail_subset_region t x.property⟩
      have hy : D.time y = 1 * p.2.val := D.signedTimeCoordinates_time t 1 ht hs₁ p
      have hp : t < 1 * p.2.val := p.2.property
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
      have ht : t < C.time z := hz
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
      have ht : t < D.time z := hz
      rw [hHi z ht.le] at hx
      exact ⟨z, hx, rfl⟩
  refine ⟨a, b, ha, hb, L, U, by linarith, ?_, ?_, ?_, ?_⟩
  · refine ⟨hLower, fun q _ _ v hv => ?_⟩
    change t < -1 * v
    have haL := L.level_mem
    change t < -1 * a at haL
    linarith [hv.2]
  · ext x
    simp only [mem_preimage, mem_Icc, mem_compl_iff, mem_union, hA, hB, not_or, not_lt]
  · intro p
    change (C.identify (p, ⟨-1 * a, _⟩)).val = (C.identify (p, ⟨-a, ha⟩)).val
    exact congrArg (fun t => (C.identify (p, t)).val) (Subtype.ext (neg_one_mul a))
  · intro p
    change (D.identify (p, ⟨1 * b, _⟩)).val = (D.identify (p, ⟨b, hb⟩)).val
    exact congrArg (fun t => (D.identify (p, t)).val) (Subtype.ext (one_mul b))

/-- Choose collared core levels for a height that is signed
cylinder time on both ends. -/
theorem exists_core_levels_of_height_eq_signed_cylinder_time
    (C : ProperCylindricalEnd (d := d) I P M) (D : ProperCylindricalEnd (d := d) I' P' M)
    (hCompact : ∀ t : ℝ, 0 < t → IsCompact (C.openTail t ∪ D.openTail t)ᶜ)
    (f : M → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hLo : ∀ x : C.region, t ≤ C.time x → f x.val = -C.time x)
    (hHi : ∀ x : D.region, t ≤ D.time x → f x.val = D.time x) :
    ∃ (a b : ℝ) (ha : 0 < -a) (hb : 0 < b)
        (L : HeightProductCollar (J (d + 1)) I (P := P) f a)
        (U : HeightProductCollar (J (d + 1)) I' (P := P') f b),
      a < b ∧ f ⁻¹' Icc a b = (C.openTail (-a) ∪ D.openTail b)ᶜ ∧
      (∀ p, (L.identify (p, ⟨a, L.level_mem⟩)).val = (C.identify (p, ⟨-a, ha⟩)).val) ∧
      ∀ p, (U.identify (p, ⟨b, U.level_mem⟩)).val = (D.identify (p, ⟨b, hb⟩)).val := by
  obtain ⟨a, b, ha, hb, L, U, hab, _, hCore, hLower, hUpper⟩ :=
    exists_core_levels_with_full_lower_collar_of_signed_cylinder_time C D hCompact f hf ht hLo hHi
  exact ⟨a, b, ha, hb, L, U, hab, hCore, hLower, hUpper⟩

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
  obtain ⟨a, b, ha, hb, L, U, hab, hCore, hCL, hCU⟩ :=
    exists_core_levels_of_height_eq_signed_cylinder_time C D hCompact f hf.continuous (by norm_num) hLo hHi
  exact ⟨f, a, b, hf, hab, hBand, ha, hb, L, U, hCore, hCL, hCU, hFin, hDistinct, hHess⟩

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
