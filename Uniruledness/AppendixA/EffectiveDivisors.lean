import Uniruledness.AppendixA.ToricSections
import Uniruledness.AppendixA.IntersectionArithmetic

/-!
# Effective representatives of toric Cartier data

An exponent in the Laurent expansion of a nonzero section gives an
effective representative of the same integral divisor class. For this
fan, every effective class has a unique representative supported on
`D₀, D₁, D₃`.
-/

namespace Uniruledness.AppendixA

theorem classCoordinates_sub_eq_zero_iff (d e : InvariantDivisor) :
    classCoordinates (e - d) = ⟨0, 0, 0⟩ ↔ classCoordinates e = classCoordinates d := by
  constructor
  · intro h
    have hx := congrArg Ray.x h
    have hy := congrArg Ray.y h
    have hz := congrArg Ray.z h
    simp [classCoordinates] at hx hy hz
    simp only [classCoordinates, Ray.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  · intro h
    have hx := congrArg Ray.x h
    have hy := congrArg Ray.y h
    have hz := congrArg Ray.z h
    simp [classCoordinates] at hx hy hz
    simp only [classCoordinates, Pi.sub_apply, Ray.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

theorem classCoordinates_eq_iff_principalDifference (d e : InvariantDivisor) :
    classCoordinates e = classCoordinates d ↔
      ∃ m : Character, e = d + principalCharacterCoefficients m := by
  rw [← classCoordinates_sub_eq_zero_iff, classCoordinates_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨![m.x, m.y, m.z], ?_⟩
    funext a
    have ha := congrFun hm a
    change characterDivisor m a = e a - d a at ha
    change e a = d a + characterDivisor m a
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m 0, m 1, m 2⟩, by
      funext a
      change rayPairing a m = d a + rayPairing a m - d a
      omega⟩

theorem ToricSection.exists_nonzero_iff_effective (R : Type*) [CommRing R] [Nontrivial R]
    (d : InvariantDivisor) :
    (∃ σ : ToricSection R d, σ.toTorus ≠ 0) ↔
      ∃ e : InvariantDivisor, (∀ a, 0 ≤ e a) ∧ classCoordinates e = classCoordinates d := by
  rw [ToricSection.exists_nonzero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨d + principalCharacterCoefficients m, fun a => ?_, ?_⟩
    · change 0 ≤ d a + rayPairing a m
      rw [add_comm]
      exact hm a
    · exact (classCoordinates_eq_iff_principalDifference d _).mpr ⟨m, rfl⟩
  · rintro ⟨e, he, hc⟩
    obtain ⟨m, rfl⟩ := (classCoordinates_eq_iff_principalDifference d e).mp hc
    refine ⟨m, fun a => ?_⟩
    rw [add_comm]
    exact he a

/-- Coordinates in the ordered effective generators `D₀, D₁, D₃`. -/
def effectiveCoordinates (p : Ray) : Ray :=
  ⟨p.y + p.z, p.x + 2 * p.y + p.z, p.x + 2 * p.y + 2 * p.z⟩

theorem effectiveCoordinates_classCoordinates (d : InvariantDivisor) :
    effectiveCoordinates (classCoordinates d) = ⟨d 0 + d 5, d 1 + d 2 + d 5, d 2 + d 3 + d 4 + 2 * d 5⟩ := by
  simp only [effectiveCoordinates, classCoordinates, Ray.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

/-- Use only the three effective generators. -/
def effectiveRepresentative (p : Ray) : InvariantDivisor :=
  fun i => if i = 0 then p.x else if i = 1 then p.y else if i = 3 then p.z else 0

private theorem classCoordinates_effectiveRepresentative (p : Ray) :
    classCoordinates (effectiveRepresentative p) = ⟨-2 * p.x + p.z, p.x + p.y - p.z, -p.y + p.z⟩ := by
  simp [classCoordinates, effectiveRepresentative]

theorem classCoordinates_effectiveCoordinates (p : Ray) :
    classCoordinates (effectiveRepresentative (effectiveCoordinates p)) = p := by
  rcases p with ⟨x, y, z⟩
  rw [classCoordinates_effectiveRepresentative]
  simp only [effectiveCoordinates, Ray.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem effectiveCoordinates_effectiveRepresentative (p : Ray) :
    effectiveCoordinates (classCoordinates (effectiveRepresentative p)) = p := by
  rcases p with ⟨x, y, z⟩
  rw [classCoordinates_effectiveRepresentative]
  simp only [effectiveCoordinates, Ray.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem effectiveRepresentative_nonneg_iff (p : Ray) :
    (∀ a, 0 ≤ effectiveRepresentative p a) ↔ 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z := by
  constructor
  · intro h
    exact ⟨by simpa [effectiveRepresentative] using h 0,
      by simpa [effectiveRepresentative] using h 1, by simpa [effectiveRepresentative] using h 3⟩
  · rintro ⟨hx, hy, hz⟩ a
    unfold effectiveRepresentative
    split
    · exact hx
    split
    · exact hy
    split
    · exact hz
    · exact le_rfl

theorem exists_effectiveRepresentative_iff (p : Ray) :
    (∃ d : InvariantDivisor, (∀ a, 0 ≤ d a) ∧ classCoordinates d = p) ↔
      0 ≤ (effectiveCoordinates p).x ∧ 0 ≤ (effectiveCoordinates p).y ∧ 0 ≤ (effectiveCoordinates p).z := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [effectiveCoordinates_classCoordinates]
    exact ⟨add_nonneg (hd 0) (hd 5), add_nonneg (add_nonneg (hd 1) (hd 2)) (hd 5),
      add_nonneg (add_nonneg (add_nonneg (hd 2) (hd 3)) (hd 4)) (mul_nonneg (by decide) (hd 5))⟩
  · intro h
    exact ⟨effectiveRepresentative (effectiveCoordinates p), (effectiveRepresentative_nonneg_iff _).mpr h,
      classCoordinates_effectiveCoordinates p⟩

theorem ToricSection.exists_nonzero_iff_effectiveCoordinates (R : Type*) [CommRing R] [Nontrivial R]
    (d : InvariantDivisor) :
    (∃ σ : ToricSection R d, σ.toTorus ≠ 0) ↔
      0 ≤ (effectiveCoordinates (classCoordinates d)).x ∧
      0 ≤ (effectiveCoordinates (classCoordinates d)).y ∧
      0 ≤ (effectiveCoordinates (classCoordinates d)).z := by
  rw [ToricSection.exists_nonzero_iff_effective]
  exact exists_effectiveRepresentative_iff _

theorem threeL_effectiveCoordinates : effectiveCoordinates threeL = ⟨2, -1, 1⟩ := by
  decide

theorem threeL_no_nonzero_toricSection (R : Type*) [CommRing R] [Nontrivial R] (d : InvariantDivisor)
    (hd : classCoordinates d = threeL) (σ : ToricSection R d) : σ.toTorus = 0 := by
  by_contra h
  have h' := (ToricSection.exists_nonzero_iff_effectiveCoordinates R d).mp ⟨σ, h⟩
  rw [hd, threeL_effectiveCoordinates] at h'
  exact (by decide : ¬ ((0 : ℤ) ≤ -1)) h'.2.1

end Uniruledness.AppendixA
