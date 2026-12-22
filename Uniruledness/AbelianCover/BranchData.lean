import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Branch data for the degree-27 Kummer cover

The four inertia labels are the three coordinate vectors and their negative sum.
Residue carries give the multiplication rule on character summands.
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry
open scoped BigOperators

abbrev CoverCharacter := Fin 3 → ZMod 3

/-- The map from the four inertia coordinates to the deck group. -/
def inertiaMap : (Fin 4 → ZMod 3) →ₗ[ZMod 3] CoverCharacter where
  toFun a j := a j.castSucc - a 3
  map_add' a b := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The label of the corresponding branch divisor. -/
def inertiaLabel (i : Fin 4) : CoverCharacter := inertiaMap (Pi.single i 1)

theorem inertiaLabel_table :
    inertiaLabel = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The inertia map has kernel the diagonal copy of Z/3. -/
theorem inertiaMap_eq_zero_iff (a : Fin 4 → ZMod 3) :
    inertiaMap a = 0 ↔ ∀ i, a i = a 3 := by
  constructor
  · intro h i
    have hZero (j : Fin 3) : a j.castSucc = a 3 :=
      sub_eq_zero.mp (congrFun h j)
    fin_cases i
    · exact hZero 0
    · exact hZero 1
    · exact hZero 2
    · rfl
  · intro h
    funext j
    exact sub_eq_zero.mpr (h j.castSucc)

theorem inertiaMap_surjective : Function.Surjective inertiaMap := by
  intro b
  refine ⟨![b 0, b 1, b 2, 0], ?_⟩
  funext j
  fin_cases j <;> simp [inertiaMap, Fin.castSucc, Fin.castLE]

/-- Any proper subset of the four inertia labels is linearly independent. -/
theorem inertiaMap_injOn_missing (i : Fin 4) :
    Set.InjOn inertiaMap {a | a i = 0} := by
  intro a ha b hb h
  have hd : inertiaMap (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hDiag := (inertiaMap_eq_zero_iff (a - b)).mp hd
  have hz : (a - b) 3 = 0 := (hDiag i).symm.trans (by
    change a i - b i = 0
    rw [show a i = 0 from ha, show b i = 0 from hb, sub_zero])
  exact sub_eq_zero.mp (funext fun j => (hDiag j).trans hz)

/-- The four branch residues before choosing integer representatives. -/
def branchValue (a : CoverCharacter) (i : Fin 4) : ZMod 3 :=
  ∑ j : Fin 3, a j * inertiaLabel i j

def branchResidue (a : CoverCharacter) (i : Fin 4) : ℕ :=
  (branchValue a i).val

def characterDegree (a : CoverCharacter) : ℕ := (∑ i, branchResidue a i) / 3

theorem coverCharacter_card : Fintype.card CoverCharacter = 27 := by
  simp [CoverCharacter]

theorem branchResidue_sum_dvd (a : CoverCharacter) : 3 ∣ ∑ i, branchResidue a i := by
  have h : ∀ x y z : ZMod 3, 3 ∣ ∑ i, branchResidue ![x, y, z] i := by decide
  have ha : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  simpa only [ha] using h (a 0) (a 1) (a 2)

/-- Each nonzero character summand is twisted by either -H or -2H. -/
theorem characterDegree_eq_one_or_two (a : CoverCharacter) (ha : a ≠ 0) :
    characterDegree a = 1 ∨ characterDegree a = 2 := by
  have h : ∀ x y z : ZMod 3, (![x, y, z] : CoverCharacter) ≠ 0 →
      characterDegree ![x, y, z] = 1 ∨ characterDegree ![x, y, z] = 2 := by decide
  have he : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  exact (he ▸ h (a 0) (a 1) (a 2)) ha

theorem branchResidue_add (a b : CoverCharacter) (i : Fin 4) :
    branchResidue (a + b) i = (branchResidue a i + branchResidue b i) % 3 := by
  have h : branchValue (a + b) i = branchValue a i + branchValue b i := by
    simp [branchValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [branchResidue, h, ZMod.val_add]

/-- Multiplication of two character summands contributes this power of the branch section. -/
def branchCarry (a b : CoverCharacter) (i : Fin 4) : ℕ :=
  (branchResidue a i + branchResidue b i) / 3

theorem branchResidue_add_carry (a b : CoverCharacter) (i : Fin 4) :
    branchResidue a i + branchResidue b i = 3 * branchCarry a b i + branchResidue (a + b) i := by
  rw [branchCarry, branchResidue_add]
  omega

/-- The carries in the branch factors agree for the two associations of a triple product. -/
theorem branchCarry_assoc (a b c : CoverCharacter) (i : Fin 4) :
    branchCarry a b i + branchCarry (a + b) c i =
      branchCarry b c i + branchCarry a (b + c) i := by
  have h₁ := branchResidue_add_carry a b i
  have h₂ := branchResidue_add_carry (a + b) c i
  have h₃ := branchResidue_add_carry b c i
  have h₄ := branchResidue_add_carry a (b + c) i
  rw [add_assoc] at h₂
  omega

theorem characterDegree_add_carry (a b : CoverCharacter) :
    characterDegree a + characterDegree b = characterDegree (a + b) + ∑ i, branchCarry a b i := by
  have h (c : CoverCharacter) : 3 * characterDegree c = ∑ i, branchResidue c i :=
    Nat.mul_div_cancel' (branchResidue_sum_dvd c)
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => branchResidue_add_carry a b i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [← h a, ← h b, ← h (a + b)] at hh
  omega

/-- Orders along the first three branch divisors detect nontrivial products modulo cubes. -/
theorem branchProduct_isCube_only_trivial {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (f : Fin 3 → X.functionField) (hf : ∀ i, f i ≠ 0) (x : Fin 3 → X)
    (hOrd : ∀ i j, Scheme.ord (f i) (x j) = if i = j then 1 else 0)
    (a : Fin 3 → Fin 3) (b : X.functionField)
    (hCube : b ^ 3 = ∏ i, f i ^ (a i).val) : a = 0 := by
  classical
  funext j
  have h := congrArg (fun u : X.functionField => Scheme.ord u (x j)) hCube
  change Scheme.ord (b ^ 3) (x j) = Scheme.ord (∏ i, f i ^ (a i).val) (x j) at h
  rw [Scheme.ord_pow, Scheme.ord_prod _ _ _ (fun i _ => pow_ne_zero _ (hf i))] at h
  simp only [Scheme.ord_pow, hOrd] at h
  have hSum : ∑ i : Fin 3, ((a i).val : ℤ) * (if i = j then 1 else 0) = ((a j).val : ℤ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hSum] at h
  apply Fin.ext
  have hj := (a j).isLt
  change (a j).val = 0
  omega

end Uniruledness.AbelianCover
