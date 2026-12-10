import Uniruledness.AppendixA.EffectiveDivisors
import Uniruledness.AppendixA.WallPairing

/-!
# Generation by sections on the maximal charts

The character opposite to the equation of a divisor on a maximal chart
is a global section precisely when that chart's six slacks are nonnegative.
For this fan, simultaneous nonnegativity gives the weak wall inequalities.
-/

namespace Uniruledness.AppendixA

/-- The slack of the character that is constant one in the frame of chart `i`. -/
def divisorSlack (d : InvariantDivisor) (i : MaximalChart) (a : Fin 6) : ℤ :=
  d a - rayPairing a (divisorLocalCharacter d i)

theorem divisorLocalCharacter_zsmul (n : ℤ) (d : InvariantDivisor) (i : MaximalChart) :
    divisorLocalCharacter (n • d) i = n • divisorLocalCharacter d i := by
  apply character_eq_of_chartPairings_eq i
  intro a ha
  rw [divisorLocalCharacter_pairing _ i ha, map_zsmul, divisorLocalCharacter_pairing _ i ha]
  exact Pi.smul_apply n d a

theorem divisorSlack_add (d e : InvariantDivisor) (i : MaximalChart) (a : Fin 6) :
    divisorSlack (d + e) i a = divisorSlack d i a + divisorSlack e i a := by
  simp only [divisorSlack, Pi.add_apply, divisorLocalCharacter_add, map_add]
  omega

theorem divisorSlack_zsmul (n : ℤ) (d : InvariantDivisor) (i : MaximalChart) (a : Fin 6) :
    divisorSlack (n • d) i a = n * divisorSlack d i a := by
  unfold divisorSlack
  rw [divisorLocalCharacter_zsmul, map_zsmul, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
  change n * d a - n * rayPairing a (divisorLocalCharacter d i) =
    n * (d a - rayPairing a (divisorLocalCharacter d i))
  exact (mul_sub _ _ _).symm

@[simp] theorem divisorSlack_principal (m : Character) (i : MaximalChart) (a : Fin 6) :
    divisorSlack (principalCharacterCoefficients m) i a = 0 := by
  simp [divisorSlack, principalCharacterCoefficients, divisorLocalCharacter_principal]

def divisorSlackCoefficients (i : MaximalChart) (a : Fin 6) : Ray :=
  ⟨divisorSlack (liftCoordinates ⟨1, 0, 0⟩) i a, divisorSlack (liftCoordinates ⟨0, 1, 0⟩) i a,
    divisorSlack (liftCoordinates ⟨0, 0, 1⟩) i a⟩

private theorem liftCoordinates_sum_basis (p : Ray) :
    liftCoordinates p = p.x • liftCoordinates ⟨1, 0, 0⟩ + p.y • liftCoordinates ⟨0, 1, 0⟩ +
      p.z • liftCoordinates ⟨0, 0, 1⟩ := by
  funext a
  fin_cases a <;> simp [liftCoordinates, Pi.add_apply, zsmul_eq_mul]

theorem divisorSlack_eq_coordinates (d : InvariantDivisor) (i : MaximalChart) (a : Fin 6) :
    divisorSlack d i a = (classCoordinates d).dot (divisorSlackCoefficients i a) := by
  let p := classCoordinates d
  obtain ⟨m, hm⟩ := (classCoordinates_eq_iff_principalDifference (liftCoordinates p) d).mp
    (classCoordinates_lift p).symm
  change divisorSlack d i a = p.dot _
  rw [hm, divisorSlack_add, divisorSlack_principal, add_zero, liftCoordinates_sum_basis,
    divisorSlack_add, divisorSlack_add]
  rw [divisorSlack_zsmul, divisorSlack_zsmul, divisorSlack_zsmul]
  rfl

theorem divisorSlackCoefficients_nonneg (i : MaximalChart) (a : Fin 6) :
    0 ≤ (divisorSlackCoefficients i a).x ∧ 0 ≤ (divisorSlackCoefficients i a).y ∧
      0 ≤ (divisorSlackCoefficients i a).z := by
  fin_cases i <;> fin_cases a <;> decide

theorem divisorSlack_nonneg_iff (d : InvariantDivisor) :
    (∀ i a, 0 ≤ divisorSlack d i a) ↔
      0 ≤ (classCoordinates d).x ∧ 0 ≤ (classCoordinates d).y ∧ 0 ≤ (classCoordinates d).z := by
  constructor
  · intro h
    have hP : divisorSlackCoefficients 4 4 = ⟨1, 0, 0⟩ := by decide
    have hQ : divisorSlackCoefficients 6 1 = ⟨0, 1, 0⟩ := by decide
    have hH : divisorSlackCoefficients 2 4 = ⟨0, 0, 1⟩ := by decide
    exact ⟨by simpa [divisorSlack_eq_coordinates, hP, Ray.dot] using h 4 4,
      by simpa [divisorSlack_eq_coordinates, hQ, Ray.dot] using h 6 1,
      by simpa [divisorSlack_eq_coordinates, hH, Ray.dot] using h 2 4⟩
  · rintro ⟨hp, hq, hh⟩ i a
    obtain ⟨hx, hy, hz⟩ := divisorSlackCoefficients_nonneg i a
    rw [divisorSlack_eq_coordinates, Ray.dot]
    exact add_nonneg (add_nonneg (mul_nonneg hp hx) (mul_nonneg hq hy)) (mul_nonneg hh hz)

theorem sectionOnTorus_one (R : Type*) [CommRing R] (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) :
    sectionOnTorus R d i s 1 = AddMonoidAlgebra.single (-divisorLocalCharacter d i) 1 := by
  rw [AddMonoidAlgebra.one_def, sectionOnTorus_single]
  congr 1
  change 0 - divisorLocalCharacter d i = _
  exact zero_sub _

/-- The chart has a global section equal to one in its local frame exactly when
the character selected by that frame satisfies every divisor inequality. -/
theorem ToricSection.exists_one_onChart_iff (R : Type*) [CommRing R] [Nontrivial R]
    (d : InvariantDivisor) (i : MaximalChart) :
    (∃ σ : ToricSection R d, σ.onChart i = 1) ↔ ∀ a, 0 ≤ divisorSlack d i a := by
  let m := -divisorLocalCharacter d i
  have hs : (AddMonoidAlgebra.single m (1 : R)).coeff.support = {m} := by
    simp [AddMonoidAlgebra.coeff_single]
  constructor
  · rintro ⟨σ, h⟩ a
    have hf : σ.toTorus = AddMonoidAlgebra.single m 1 := by
      rw [← σ.toTorus_onChart i, h, sectionOnTorus_one]
    have hm : m ∈ σ.toTorus.coeff.support := by
      simpa only [hf, hs] using Finset.mem_singleton_self m
    simpa [m, divisorSlack, sub_eq_add_neg, add_comm] using σ.weight_nonneg m hm a
  · intro h
    obtain ⟨σ, hf⟩ := (ToricSection.mem_range_toTorus_iff (d := d) (AddMonoidAlgebra.single m (1 : R))).mpr (by
      intro w hw a
      rw [hs, Finset.mem_singleton] at hw
      simpa [hw, m, divisorSlack, sub_eq_add_neg, add_comm] using h a)
    refine ⟨σ, sectionOnTorus_injective R d i (chartFacets i) ?_⟩
    rw [σ.toTorus_onChart, hf, sectionOnTorus_one]

theorem ToricSection.exists_one_on_each_chart_iff (R : Type*) [CommRing R] [Nontrivial R]
    (d : InvariantDivisor) :
    (∀ i, ∃ σ : ToricSection R d, σ.onChart i = 1) ↔
      0 ≤ (classCoordinates d).x ∧ 0 ≤ (classCoordinates d).y ∧ 0 ≤ (classCoordinates d).z := by
  simp_rw [ToricSection.exists_one_onChart_iff]
  exact divisorSlack_nonneg_iff d

theorem wallCombinationDegree_nonneg_iff (R : Type*) [CommRing R] [IsDomain R] (d : InvariantDivisor) :
    (∀ w, 0 ≤ wallCombinationDegree R d w) ↔
      0 ≤ (classCoordinates d).x ∧ 0 ≤ (classCoordinates d).y ∧ 0 ≤ (classCoordinates d).z := by
  simp only [wallCombinationDegree_eq_pairing, wallNumericalClass_eq_curveClass]
  constructor
  · intro h
    have hx : (indexedWallRelation 0).curveClass = ⟨1, 0, 0⟩ := by decide
    have hy : (indexedWallRelation 9).curveClass = ⟨0, 1, 0⟩ := by decide
    have hz : (indexedWallRelation 3).curveClass = ⟨0, 0, 1⟩ := by decide
    exact ⟨by simpa [hx, Ray.dot] using h 0, by simpa [hy, Ray.dot] using h 9,
      by simpa [hz, Ray.dot] using h 3⟩
  · rintro ⟨hp, hq, hh⟩ w
    have h (w : WallIndex) :
        0 ≤ (indexedWallRelation w).curveClass.x ∧ 0 ≤ (indexedWallRelation w).curveClass.y ∧
          0 ≤ (indexedWallRelation w).curveClass.z := by fin_cases w <;> decide
    obtain ⟨hx, hy, hz⟩ := h w
    exact add_nonneg (add_nonneg (mul_nonneg hp hx) (mul_nonneg hq hy)) (mul_nonneg hh hz)

theorem ToricSection.exists_one_on_each_chart_iff_wallDegrees (R : Type*) [CommRing R] [IsDomain R]
    (d : InvariantDivisor) :
    (∀ i, ∃ σ : ToricSection R d, σ.onChart i = 1) ↔ ∀ w, 0 ≤ wallCombinationDegree R d w := by
  rw [ToricSection.exists_one_on_each_chart_iff, wallCombinationDegree_nonneg_iff]

end Uniruledness.AppendixA
