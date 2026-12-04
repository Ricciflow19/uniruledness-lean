import Uniruledness.AppendixA.WallTransitions
import Uniruledness.AppendixA.DivisorLattice

/-!
# Cartier data for the invariant divisors

An integral invariant divisor gives an equation in the Laurent character
algebra on each maximal cone. On a common face the corresponding ratio is a
unit of the face ring. These units give the transition functions in the
local frames of the associated line bundle.
-/

namespace Uniruledness.AppendixA

universe u

variable {s t : Finset (Fin 6)} {i j k : MaximalChart}

/-- The local exponent of an invariant divisor, specified by its weights on a chart. -/
def divisorLocalCharacter (d : InvariantDivisor) (i : MaximalChart) : Character :=
  fromChartCoordinates i (fun v => d (chartFacet i v))

theorem divisorLocalCharacter_pairing (d : InvariantDivisor) (i : MaximalChart)
    {a : Fin 6} (ha : a ∈ chartFacets i) :
    rayPairing a (divisorLocalCharacter d i) = d a := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
  exact congrFun (chartCoordinates_from i _) v

theorem character_eq_of_chartPairings_eq (i : MaximalChart) {m n : Character}
    (h : ∀ a ∈ chartFacets i, rayPairing a m = rayPairing a n) : m = n := by
  rw [← fromChartCoordinates_chart i m, ← fromChartCoordinates_chart i n]
  apply congrArg (fromChartCoordinates i)
  funext v
  exact h _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)

theorem divisorLocalCharacter_add (d e : InvariantDivisor) (i : MaximalChart) :
    divisorLocalCharacter (d + e) i = divisorLocalCharacter d i + divisorLocalCharacter e i := by
  apply character_eq_of_chartPairings_eq i
  intro a ha
  simp [divisorLocalCharacter_pairing _ i ha]

theorem divisorLocalCharacter_boundary (hs : s ⊆ chartFacets i) (a : Fin 6) :
    divisorLocalCharacter (boundaryDivisor a) i = (rayExponent hs a : Character) := by
  apply character_eq_of_chartPairings_eq i
  intro b hb
  rw [divisorLocalCharacter_pairing _ i hb]
  change boundaryDivisor a b = rayPairing b (rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) a)
  rw [rayExponent_pairing Finset.Subset.rfl a hb]
  simp [boundaryDivisor, eq_comm]

/-- Coefficients of the principal divisor of a Laurent character. -/
def principalCharacterCoefficients (m : Character) : InvariantDivisor :=
  fun a => rayPairing a m

theorem divisorLocalCharacter_principal (m : Character) (i : MaximalChart) :
    divisorLocalCharacter (principalCharacterCoefficients m) i = m :=
  fromChartCoordinates_chart i m

theorem divisorLocalCharacter_eq_of_zero_on_chart (d : InvariantDivisor) (i : MaximalChart)
    (h : ∀ a ∈ chartFacets i, d a = 0) : divisorLocalCharacter d i = 0 := by
  apply character_eq_of_chartPairings_eq i
  intro a ha
  simpa [divisorLocalCharacter_pairing _ i ha] using h a ha

variable (R : Type u) [CommRing R]

theorem characterUnit_zero :
    characterUnit R (0 : Character) (s := s) (by simp) = 1 := by
  apply Units.ext
  rw [characterUnit_val, Units.val_one, AddMonoidAlgebra.one_def]
  rfl

theorem characterUnit_eq_one_of_zero (m : Character) (h : m = 0)
    (hm : ∀ a ∈ s, rayPairing a m = 0) : characterUnit R m hm = 1 := by
  subst m
  exact characterUnit_zero R

theorem characterUnit_add (m n : Character) (hm : ∀ a ∈ s, rayPairing a m = 0)
    (hn : ∀ a ∈ s, rayPairing a n = 0) :
    characterUnit R (m + n) (fun a ha => by simp [hm a ha, hn a ha]) =
      characterUnit R m hm * characterUnit R n hn := by
  apply Units.ext
  rw [Units.val_mul, characterUnit_val, characterUnit_val, characterUnit_val,
    AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

theorem characterUnit_restrict (h : t ⊆ s) (m : Character)
    (hm : ∀ a ∈ s, rayPairing a m = 0) :
    Units.map (restrictChartRing R h).toMonoidHom (characterUnit R m hm) =
      characterUnit R m (fun a ha => hm a (h ha)) := by
  apply Units.ext
  change restrictChartRing R h (↑(characterUnit R m hm) : ChartRing R s) = _
  rw [characterUnit_val, restrictChartRing_single, characterUnit_val]
  rfl

theorem characterUnit_eq_one_iff [Nontrivial R] (m : Character)
    (hm : ∀ a ∈ s, rayPairing a m = 0) : characterUnit R m hm = 1 ↔ m = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun x : (ChartRing R s)ˣ => (x : ChartRing R s)) h
    rw [characterUnit_val, Units.val_one, AddMonoidAlgebra.one_def] at hv
    exact congrArg Subtype.val (AddMonoidAlgebra.single_left_injective one_ne_zero hv)
  · rintro rfl
    exact characterUnit_zero R

/-- The local change from the frame on chart `j` to the frame on chart `i`. -/
noncomputable def divisorTransition (d : InvariantDivisor) (hi : s ⊆ chartFacets i)
    (hj : s ⊆ chartFacets j) : (ChartRing R s)ˣ :=
  characterUnit R (divisorLocalCharacter d i - divisorLocalCharacter d j) (fun a ha => by
    simp [divisorLocalCharacter_pairing _ i (hi ha), divisorLocalCharacter_pairing _ j (hj ha)])

theorem divisorTransition_self (d : InvariantDivisor) (hi : s ⊆ chartFacets i) :
    divisorTransition R d hi hi = 1 := by
  unfold divisorTransition
  exact characterUnit_eq_one_of_zero R _ (sub_self _) _

theorem divisorTransition_cocycle (d : InvariantDivisor)
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) (hk : s ⊆ chartFacets k) :
    divisorTransition R d hi hj * divisorTransition R d hj hk = divisorTransition R d hi hk := by
  unfold divisorTransition
  rw [← characterUnit_add]
  congr 1
  abel

theorem divisorTransition_restrict (d : InvariantDivisor) (h : t ⊆ s)
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    Units.map (restrictChartRing R h).toMonoidHom (divisorTransition R d hi hj) =
      divisorTransition R d (h.trans hi) (h.trans hj) := by
  unfold divisorTransition
  exact characterUnit_restrict R h _ _

theorem divisorTransition_add (d e : InvariantDivisor)
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    divisorTransition R (d + e) hi hj =
      divisorTransition R d hi hj * divisorTransition R e hi hj := by
  unfold divisorTransition
  rw [← characterUnit_add]
  congr 1
  simp only [divisorLocalCharacter_add]
  abel

theorem divisorTransition_principal (m : Character) (hi : s ⊆ chartFacets i)
    (hj : s ⊆ chartFacets j) :
    divisorTransition R (principalCharacterCoefficients m) hi hj = 1 := by
  unfold divisorTransition
  have hm : divisorLocalCharacter (principalCharacterCoefficients m) i -
      divisorLocalCharacter (principalCharacterCoefficients m) j = 0 := by
    simp [divisorLocalCharacter_principal]
  exact characterUnit_eq_one_of_zero R _ hm _

theorem divisorTransition_eq_wallRayTransition (w : WallIndex) (a : Fin 6) :
    divisorTransition R (boundaryDivisor a) (wallRays_subset_chart w 0) (wallRays_subset_chart w 1) =
      wallRayTransitionUnit R w a := by
  apply Units.ext
  rw [divisorTransition, wallRayTransitionUnit, characterUnit_val, characterUnit_val]
  apply congrArg (fun m : characterMonoid (wallRays w) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change divisorLocalCharacter (boundaryDivisor a) (wallChart w 0) -
      divisorLocalCharacter (boundaryDivisor a) (wallChart w 1) = _
  rw [divisorLocalCharacter_boundary (wallRays_subset_chart w 0),
    divisorLocalCharacter_boundary (wallRays_subset_chart w 1)] <;> rfl

end Uniruledness.AppendixA
