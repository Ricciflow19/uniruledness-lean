import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Finsupp.LSum
import Uniruledness.AbelianCover.BranchData

/-!
# The local algebra of the Kummer character summands

In local frames each character has one basis element. Multiplying basis
elements multiplies the branch sections to the powers given by the carries.
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R : Type*} [CommRing R] (s : Fin 4 → R)

/-- The branch-section factor in the product of two character basis elements. -/
def branchFactor (a b : CoverCharacter) : R := ∏ i, s i ^ branchCarry a b i

private theorem branchFactor_comm (a b : CoverCharacter) :
    branchFactor s a b = branchFactor s b a := by
  simp only [branchFactor, branchCarry]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm (branchResidue a i)]

@[simp]
private theorem branchFactor_zero_left (a : CoverCharacter) : branchFactor s 0 a = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h : branchCarry 0 a i = 0 := by
    have hz : branchResidue 0 i = 0 := by simp [branchResidue, branchValue]
    rw [branchCarry, hz, zero_add]
    exact Nat.div_eq_of_lt (ZMod.val_lt (branchValue a i))
  rw [h, pow_zero]

private theorem branchFactor_assoc (a b c : CoverCharacter) :
    branchFactor s a b * branchFactor s (a + b) c =
      branchFactor s b c * branchFactor s a (b + c) := by
  simp only [branchFactor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add, branchCarry_assoc]

private abbrev CharacterModule (R : Type*) [CommRing R] := CoverCharacter →₀ R

private noncomputable def branchMulRight (a : CoverCharacter) : CharacterModule R →ₗ[R] CharacterModule R :=
  Finsupp.lsum R (fun b => (LinearMap.id : R →ₗ[R] R).smulRight
    (Finsupp.single (a + b) (branchFactor s a b)))

private noncomputable def branchMul :
    CharacterModule R →ₗ[R] CharacterModule R →ₗ[R] CharacterModule R :=
  Finsupp.lsum R (fun a => (LinearMap.id : R →ₗ[R] R).smulRight (branchMulRight s a))

@[simp]
private theorem branchMul_single (a b : CoverCharacter) (r t : R) :
    branchMul s (Finsupp.single a r) (Finsupp.single b t) =
      Finsupp.single (a + b) (r * t * branchFactor s a b) := by
  simp [branchMul, branchMulRight, Finsupp.smul_single, smul_eq_mul, mul_assoc]

private theorem branchMul_comm (x y : CharacterModule R) : branchMul s x y = branchMul s y x := by
  induction x using Finsupp.induction_linear generalizing y with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, h₁, h₂]
    | single b t => simp only [branchMul_single, branchFactor_comm s b a, add_comm b a, mul_comm t r]

private theorem branchMul_assoc (x y z : CharacterModule R) :
    branchMul s (branchMul s x y) z = branchMul s x (branchMul s y z) := by
  induction x using Finsupp.induction_linear generalizing y z with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear generalizing z with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, h₁, h₂]
    | single b t =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ =>
        simp only [map_add]
        rw [h₁, h₂]
      | single c u =>
        simp only [branchMul_single, add_assoc]
        apply congrArg (Finsupp.single (a + (b + c)))
        calc
          _ = r * t * u * (branchFactor s a b * branchFactor s (a + b) c) := by ring
          _ = r * t * u * (branchFactor s b c * branchFactor s a (b + c)) := by
            rw [branchFactor_assoc]
          _ = _ := by ring

private theorem branchMul_constant (r : R) (x : CharacterModule R) :
    branchMul s (Finsupp.single 0 r) x = r • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | single a t => simp [Finsupp.smul_single, smul_eq_mul]

/-- The direct sum of the character lines in an affine trivialization. -/
def BranchAlgebra (_ : Fin 4 → R) : Type _ := CharacterModule R

noncomputable instance : Add (BranchAlgebra s) := inferInstanceAs (Add (CharacterModule R))
noncomputable instance : Neg (BranchAlgebra s) := inferInstanceAs (Neg (CharacterModule R))
instance : Zero (BranchAlgebra s) := inferInstanceAs (Zero (CharacterModule R))

noncomputable instance : Mul (BranchAlgebra s) := ⟨fun a b => branchMul s a b⟩
noncomputable instance : One (BranchAlgebra s) := ⟨Finsupp.single 0 1⟩

noncomputable instance : CommRing (BranchAlgebra s) := by
  have hAdd : ∀ a b c : CharacterModule R, a + b + c = a + (b + c) := add_assoc
  have hZero : ∀ a : CharacterModule R, 0 + a = a := zero_add
  have hNeg : ∀ a : CharacterModule R, -a + a = 0 := neg_add_cancel
  have hOne : ∀ a : CharacterModule R, (1 : R) • a = a := one_smul R
  exact CommRing.ofMinimalAxioms
    (fun a b c => hAdd a b c) (fun a => hZero a) (fun a => hNeg a)
    (branchMul_assoc s) (branchMul_comm s)
    (fun a => (branchMul_constant s 1 a).trans (hOne a))
    (fun a b c => (branchMul s a).map_add b c)

/-- Scalars enter through the degree-zero character. -/
noncomputable def branchAlgebraConstants : R →+* BranchAlgebra s where
  toFun r := Finsupp.single 0 r
  map_zero' := Finsupp.single_zero _
  map_one' := rfl
  map_add' _ _ := Finsupp.single_add _ _ _
  map_mul' r t := by
    change Finsupp.single 0 (r * t) = branchMul s (Finsupp.single 0 r) (Finsupp.single 0 t)
    simp

noncomputable instance : Algebra R (BranchAlgebra s) := (branchAlgebraConstants s).toAlgebra

/-- The algebra has the expected free module of character coordinates. -/
noncomputable def branchAlgebraCoordinates : BranchAlgebra s ≃ₗ[R] CharacterModule R where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let z : CharacterModule R := x
    change branchMul s (Finsupp.single 0 r) z = (r • z : CharacterModule R)
    exact branchMul_constant s r z

/-- The local branch algebra is free of rank 27 over its base ring. -/
theorem branchAlgebra_finrank [Nontrivial R] : Module.finrank R (BranchAlgebra s) = 27 := by
  rw [(branchAlgebraCoordinates s).finrank_eq, Module.finrank_finsupp_self, coverCharacter_card]

section RadicalEvaluation

variable {S : Type*} [CommRing S] [Algebra R S]

private theorem branchResidue_castSucc (a : CoverCharacter) (i : Fin 3) :
    branchResidue a i.castSucc = (a i).val := by
  unfold branchResidue branchValue
  rw [inertiaLabel_table]
  fin_cases i <;> simp [Fin.sum_univ_three, Fin.castSucc, Fin.castLE]

/-- The value assigned to the character basis element by a triple of branch radicals. -/
def branchEvaluationMonomial (t : Fin 3 → S) (a : CoverCharacter) : S :=
  algebraMap R S (s 3) ^ characterDegree a * ∏ i, t i ^ (a i).val

@[simp]
theorem branchEvaluationMonomial_zero (t : Fin 3 → S) : branchEvaluationMonomial s t 0 = 1 := by
  simp [branchEvaluationMonomial, characterDegree, branchResidue, branchValue]

/-- The cubic equations for the ratios give the same multiplication as the branch carries. -/
theorem branchEvaluationMonomial_mul (t : Fin 3 → S)
    (ht : ∀ i, t i ^ 3 * algebraMap R S (s 3) = algebraMap R S (s i.castSucc))
    (a b : CoverCharacter) :
    branchEvaluationMonomial s t a * branchEvaluationMonomial s t b =
      algebraMap R S (branchFactor s a b) * branchEvaluationMonomial s t (a + b) := by
  let u := algebraMap R S (s 3)
  let c (i : Fin 3) := branchCarry a b i.castSucc
  have hDeg : characterDegree a + characterDegree b =
      (characterDegree (a + b) + branchCarry a b 3) + ∑ i, c i := by
    rw [characterDegree_add_carry, Fin.sum_univ_castSucc]
    change characterDegree (a + b) + ((∑ i, c i) + branchCarry a b 3) = _
    omega
  have hProd : (∏ i : Fin 3, t i ^ (a i).val) * (∏ i : Fin 3, t i ^ (b i).val) =
      (∏ i : Fin 3, (t i ^ 3) ^ c i) * (∏ i : Fin 3, t i ^ ((a + b) i).val) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := branchResidue_add_carry a b i.castSucc
    simp only [branchResidue_castSucc] at h
    rw [← pow_add, h, pow_add, pow_mul]
  have hShift : (∏ i : Fin 3, (algebraMap R S (s i.castSucc)) ^ c i) =
      (∏ i : Fin 3, (t i ^ 3) ^ c i) * u ^ (∑ i, c i) := by
    calc
      _ = ∏ i : Fin 3, (t i ^ 3 * u) ^ c i := by
        apply Finset.prod_congr rfl
        intro i _
        rw [ht i]
      _ = (∏ i : Fin 3, (t i ^ 3) ^ c i) * ∏ i : Fin 3, u ^ c i := by
        simp only [mul_pow, Finset.prod_mul_distrib]
      _ = _ := by simp [Fin.prod_univ_three, Fin.sum_univ_three, pow_add]
  have hFactor : algebraMap R S (branchFactor s a b) =
      (∏ i : Fin 3, (algebraMap R S (s i.castSucc)) ^ c i) * u ^ branchCarry a b 3 := by
    rw [branchFactor, map_prod, Fin.prod_univ_castSucc]
    simp only [map_pow, c, u, show Fin.last 3 = (3 : Fin 4) by decide]
  calc
    _ = u ^ (characterDegree a + characterDegree b) *
      ((∏ i : Fin 3, t i ^ (a i).val) * (∏ i : Fin 3, t i ^ (b i).val)) := by
        rw [branchEvaluationMonomial, branchEvaluationMonomial, pow_add]
        ring
    _ = _ := by
      rw [hProd, hDeg, pow_add, pow_add, hFactor, hShift, branchEvaluationMonomial]
      ring

/-- A solution to the three cubic ratio equations evaluates the local character algebra. -/
noncomputable def evaluateBranchRadicals (t : Fin 3 → S)
    (ht : ∀ i, t i ^ 3 * algebraMap R S (s 3) = algebraMap R S (s i.castSucc)) :
    BranchAlgebra s →ₐ[R] S := by
  let e : CharacterModule R →ₗ[R] S := Finsupp.lsum R
    (fun a => (LinearMap.id : R →ₗ[R] R).smulRight (branchEvaluationMonomial s t a))
  have hEval (a : CoverCharacter) (r : R) :
      e (Finsupp.single a r) = algebraMap R S r * branchEvaluationMonomial s t a := by
    simp [e, Algebra.smul_def]
  have hMul (x y : CharacterModule R) : e (branchMul s x y) = e x * e y := by
    induction x using Finsupp.induction_linear generalizing y with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, add_mul, h₁, h₂]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
      | single b u =>
        simp only [branchMul_single, hEval, map_mul]
        rw [show algebraMap R S r * branchEvaluationMonomial s t a *
            (algebraMap R S u * branchEvaluationMonomial s t b) =
          (algebraMap R S r * algebraMap R S u) *
            (branchEvaluationMonomial s t a * branchEvaluationMonomial s t b) by ring,
          branchEvaluationMonomial_mul s t ht, mul_assoc]
  exact
    { toFun := fun x => e x
      map_zero' := e.map_zero
      map_add' := fun x y => e.map_add x y
      map_one' := by
        change e (Finsupp.single 0 1) = 1
        simp [hEval]
      map_mul' := fun x y => hMul x y
      commutes' := fun r => by
        change e (Finsupp.single 0 r) = algebraMap R S r
        simp [hEval] }

end RadicalEvaluation

section LocalRadicals

/-- A coefficient times the basis vector indexed by one character. -/
noncomputable def branchBasis (a : CoverCharacter) (r : R) : BranchAlgebra s := Finsupp.single a r

@[simp]
theorem branchBasis_mul (a b : CoverCharacter) (r t : R) :
    branchBasis s a r * branchBasis s b t = branchBasis s (a + b) (r * t * branchFactor s a b) :=
  branchMul_single s a b r t

/-- An additive map of character algebras is multiplicative if it is multiplicative
on pairs of character basis vectors with arbitrary coefficients. -/
theorem branchAlgebra_map_mul_of_basis {S : Type*} [CommRing S] (t : Fin 4 → S)
    (m : BranchAlgebra s →+ BranchAlgebra t)
    (h : ∀ (a b : CoverCharacter) (r q : R),
      m (branchBasis s a r * branchBasis s b q) = m (branchBasis s a r) * m (branchBasis s b q))
    (x y : BranchAlgebra s) : m (x * y) = m x * m y := by
  let m₀ : CharacterModule R →+ CharacterModule S := m
  have hm (x y : CharacterModule R) : m₀ (branchMul s x y) = branchMul t (m₀ x) (m₀ y) := by
    induction x using Finsupp.induction_linear generalizing y with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, h₁, h₂]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single b q => exact h a b r q
  exact hm x y

private theorem branchBasis_scale (a : CoverCharacter) (r : R) :
    algebraMap R (BranchAlgebra s) r * branchBasis s a 1 = branchBasis s a r := by
  change branchBasis s 0 r * branchBasis s a 1 = _
  simp

/-- The character selecting one of the first three inertia coordinates. -/
def branchCoordinateCharacter (i : Fin 3) : CoverCharacter := Pi.single i 1

/-- When the fourth branch section is a unit, these elements are the three local cube roots. -/
noncomputable def branchRadical (u : Rˣ) (i : Fin 3) : BranchAlgebra s :=
  branchBasis s (branchCoordinateCharacter i) (↑(u⁻¹) : R)

private theorem coordinateCharacter_self_carry (i : Fin 3) (j : Fin 4) :
    branchCarry (branchCoordinateCharacter i) (branchCoordinateCharacter i) j =
      if j = 3 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem coordinateCharacter_double_carry (i : Fin 3) (j : Fin 4) :
    branchCarry (branchCoordinateCharacter i + branchCoordinateCharacter i)
      (branchCoordinateCharacter i) j = if j = i.castSucc ∨ j = 3 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem coordinateCharacter_three_zero (i : Fin 3) :
    branchCoordinateCharacter i + branchCoordinateCharacter i + branchCoordinateCharacter i = 0 := by
  fin_cases i <;> decide

private theorem coordinateCharacter_self_factor (i : Fin 3) :
    branchFactor s (branchCoordinateCharacter i) (branchCoordinateCharacter i) = s 3 := by
  simp [branchFactor, Fin.prod_univ_four, coordinateCharacter_self_carry]

private theorem coordinateCharacter_double_factor (i : Fin 3) :
    branchFactor s (branchCoordinateCharacter i + branchCoordinateCharacter i)
      (branchCoordinateCharacter i) = s i.castSucc * s 3 := by
  fin_cases i <;>
    simp [branchFactor, Fin.prod_univ_four, coordinateCharacter_double_carry, Fin.castSucc, Fin.castLE]

/-- The coordinate basis element has cube given by the corresponding
branch equation times the square of the fourth branch equation. -/
theorem branchCoordinateBasis_cube (i : Fin 3) :
    branchBasis s (branchCoordinateCharacter i) 1 ^ 3 =
      algebraMap R (BranchAlgebra s) (s i.castSucc * s 3 ^ 2) := by
  change branchBasis s (branchCoordinateCharacter i) 1 ^ 3 =
    branchBasis s 0 (s i.castSucc * s 3 ^ 2)
  simp only [pow_succ, pow_zero, one_mul, mul_one, branchBasis_mul, coordinateCharacter_self_factor,
    coordinateCharacter_double_factor, coordinateCharacter_three_zero]
  congr 1
  ring

/-- The local radicals satisfy the equations for the three ratios with denominator the fourth branch section. -/
theorem branchRadical_cube_mul (u : Rˣ) (hu : s 3 = (u : R)) (i : Fin 3) :
    branchRadical s u i ^ 3 * algebraMap R (BranchAlgebra s) (s 3) =
      algebraMap R (BranchAlgebra s) (s i.castSucc) := by
  change branchRadical s u i ^ 3 * branchBasis s 0 (s 3) = branchBasis s 0 (s i.castSucc)
  simp only [pow_succ, pow_zero, one_mul, branchRadical, branchBasis_mul, coordinateCharacter_self_factor,
    coordinateCharacter_double_factor, coordinateCharacter_three_zero, zero_add, branchFactor_zero_left, mul_one]
  apply congrArg (branchBasis s 0)
  let v : R := ↑(u⁻¹)
  have hInv : v * s 3 = 1 := by
    rw [hu]
    change (↑(u⁻¹) : R) * ↑u = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  change v * v * s 3 * v * (s i.castSucc * s 3) * s 3 = s i.castSucc
  calc
    _ = s i.castSucc * (v * s 3) ^ 3 := by ring
    _ = _ := by rw [hInv, one_pow, mul_one]

private def characterWeight (a : CoverCharacter) : ℕ := ∑ i, (a i).val

private theorem exists_characterPredecessor (a : CoverCharacter) (ha : a ≠ 0) :
    ∃ i : Fin 3, characterWeight (a - branchCoordinateCharacter i) < characterWeight a ∧
      ∀ j : Fin 3, branchCarry (a - branchCoordinateCharacter i) (branchCoordinateCharacter i) j.castSucc = 0 := by
  have h : ∀ x y z : ZMod 3, let b : CoverCharacter := ![x, y, z]
      b ≠ 0 → ∃ i : Fin 3, characterWeight (b - branchCoordinateCharacter i) < characterWeight b ∧
        ∀ j : Fin 3, branchCarry (b - branchCoordinateCharacter i) (branchCoordinateCharacter i) j.castSucc = 0 := by
    decide
  have he : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  exact (he ▸ h (a 0) (a 1) (a 2)) ha

/-- The three local radicals generate the entire character algebra if the fourth branch section is a unit. -/
theorem branchRadicals_adjoin_eq_top (u : Rˣ) (hu : s 3 = (u : R)) :
    Algebra.adjoin R (Set.range (branchRadical s u)) = ⊤ := by
  let P := Algebra.adjoin R (Set.range (branchRadical s u))
  let v : R := ↑(u⁻¹)
  have hInv : v * s 3 = 1 := by
    rw [hu]
    change (↑(u⁻¹) : R) * ↑u = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGenerator (i : Fin 3) : branchBasis s (branchCoordinateCharacter i) 1 ∈ P := by
    have hmem : branchRadical s u i ∈ P := Algebra.subset_adjoin (Set.mem_range_self i)
    have he : algebraMap R (BranchAlgebra s) (s 3) * branchRadical s u i =
        branchBasis s (branchCoordinateCharacter i) 1 := by
      change branchBasis s 0 (s 3) * branchBasis s (branchCoordinateCharacter i) v = _
      rw [branchBasis_mul, zero_add, branchFactor_zero_left, mul_one, mul_comm (s 3) v, hInv]
    exact he ▸ P.mul_mem (P.algebraMap_mem (s 3)) hmem
  have hBasis (n : ℕ) : ∀ a : CoverCharacter, characterWeight a = n → branchBasis s a 1 ∈ P := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha
      by_cases hz : a = 0
      · subst a
        exact P.one_mem
      · obtain ⟨i, hLower, hCarry⟩ := exists_characterPredecessor a hz
        let e := branchCoordinateCharacter i
        let b := a - e
        have hb : branchBasis s b 1 ∈ P := ih _ (hLower.trans_eq ha) b rfl
        let m := branchCarry b e 3
        have hFactor : branchFactor s b e = s 3 ^ m := by
          rw [branchFactor, Fin.prod_univ_castSucc]
          have hLast : Fin.last 3 = (3 : Fin 4) := by decide
          simp [hLast, m, hCarry, b, e]
        have hMul : branchBasis s b 1 * branchBasis s e 1 =
            algebraMap R (BranchAlgebra s) (s 3 ^ m) * branchBasis s a 1 := by
          rw [branchBasis_mul, show b + e = a from sub_add_cancel a e, one_mul, one_mul, hFactor]
          exact (branchBasis_scale s a _).symm
        have he : algebraMap R (BranchAlgebra s) (v ^ m) *
            (branchBasis s b 1 * branchBasis s e 1) = branchBasis s a 1 := by
          rw [hMul, ← mul_assoc, ← map_mul, ← mul_pow, hInv, one_pow, map_one, one_mul]
        exact he ▸ P.mul_mem (P.algebraMap_mem (v ^ m)) (P.mul_mem hb (hGenerator i))
  apply top_unique
  intro x _
  have hAll (y : CharacterModule R) : (show BranchAlgebra s from y) ∈ P := by
    induction y using Finsupp.induction_linear with
    | zero => exact P.zero_mem
    | add y z hy hz => exact P.add_mem hy hz
    | single a r =>
      change branchBasis s a r ∈ P
      rw [← branchBasis_scale]
      exact P.mul_mem (P.algebraMap_mem r) (hBasis (characterWeight a) a rfl)
  exact hAll x

end LocalRadicals

end Uniruledness.AbelianCover
