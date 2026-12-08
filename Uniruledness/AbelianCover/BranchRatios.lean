import Uniruledness.AppendixA.PrincipalWeilDivisors
import Uniruledness.AbelianCover.KummerField

/-!
# Branch ratios from linearly equivalent Weil divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry
open Uniruledness.AppendixA

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- The quotient map from Weil divisors to their classes. -/
noncomputable def branchWeilClass : AlgebraicCycle.weilDivisors X ℤ →+ WeilDivisorClassGroup (X := X) :=
  QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range

variable (D : Fin 4 → AlgebraicCycle.weilDivisors X ℤ) (hClass : ∀ i, branchWeilClass (D i) = branchWeilClass (D 3))

include hClass in
private theorem branchDifference_principal (i : Fin 3) :
    D i.castSucc - D 3 ∈ (principalWeilDivisor (X := X)).range := by
  apply (QuotientAddGroup.eq_zero_iff (D i.castSucc - D 3)).mp
  change branchWeilClass (D i.castSucc - D 3) = 0
  rw [map_sub, hClass, sub_self]

/-- A ratio with principal divisor equal to the difference from the fourth branch divisor. -/
noncomputable def branchRatio (i : Fin 3) : X.functionFieldˣ :=
  let h : ∃ g : Additive X.functionFieldˣ, principalWeilDivisor g = D i.castSucc - D 3 :=
    branchDifference_principal D hClass i
  h.choose.toMul

theorem branchRatio_divisor (i : Fin 3) :
    principalWeilDivisor (Additive.ofMul (branchRatio D hClass i)) = D i.castSucc - D 3 :=
  Classical.choose_spec (show ∃ g : Additive X.functionFieldˣ,
    principalWeilDivisor g = D i.castSucc - D 3 from branchDifference_principal D hClass i)

/-- The simple coefficients of the branch divisors give the Kronecker matrix of ratio orders. -/
theorem branchRatio_order (p : Fin 3 → X)
    (hD : ∀ i j, (D i).val (p j) = if i = j.castSucc then 1 else 0) (i j : Fin 3) :
    Scheme.ord (branchRatio D hClass i : X.functionField) (p j) = if i = j then 1 else 0 := by
  have h := congrArg (fun E : AlgebraicCycle.weilDivisors X ℤ => E.val (p j))
    (branchRatio_divisor D hClass i)
  change Scheme.ord (branchRatio D hClass i : X.functionField) (p j) =
    (D i.castSucc).val (p j) - (D 3).val (p j) at h
  have he : i.castSucc = j.castSucc ↔ i = j :=
    ⟨fun e => Fin.ext (congrArg (fun z : Fin 4 => z.val) e), congrArg Fin.castSucc⟩
  have hne : (3 : Fin 4) ≠ j.castSucc := by
    intro e
    have hj := j.isLt
    have hm := congrArg Fin.val e
    change 3 = j.val at hm
    omega
  simp only [hD i.castSucc j, hD 3 j, if_neg hne, sub_zero, he] at h
  exact h

/-- Four linearly equivalent branch divisors with simple orders at the first three
branch points give the prescribed degree-27 Kummer field. -/
theorem finrank_kummerField_of_branchDivisors [CharZero X.functionField] {ζ : X.functionField}
    (hζ : IsPrimitiveRoot ζ 3) (p : Fin 3 → X)
    (hD : ∀ i j, (D i).val (p j) = if i = j.castSucc then 1 else 0) :
    Module.finrank X.functionField (KummerField (fun i => (branchRatio D hClass i : X.functionField))) = 27 :=
  finrank_kummerField_of_branchOrders _ hζ (fun i => (branchRatio D hClass i).ne_zero) p
    (branchRatio_order D hClass p hD)

end Uniruledness.AbelianCover
