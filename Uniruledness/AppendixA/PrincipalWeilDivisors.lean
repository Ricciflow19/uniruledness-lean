import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Principal Weil divisors

For an integral Noetherian scheme, a nonzero rational function is a unit on
a nonempty open. Its orders of vanishing have finite support, and the
resulting cycle gives a principal Weil divisor.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Function Order Set TopologicalSpace

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- Only finitely many codimension-one points can have nonzero order of vanishing. -/
theorem finite_support_ord (f : X.functionField) : (Function.support (Scheme.ord f)).Finite := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨U, _, a, hU, hfa, ha⟩ := exists_isUnit_germ_eq X f hf
  letI := hU
  have hClosed : IsClosed ((U : Set X)ᶜ) := U.isOpen.isClosed_compl
  letI : QuasiSober (↥((U : Set X)ᶜ)) :=
    hClosed.isClosedEmbedding_subtypeVal.quasiSober
  have hC : closure ((U : Set X)ᶜ) ≠ Set.univ := by
    rw [hClosed.closure_eq]
    obtain ⟨x⟩ := hU
    intro h
    have hx : x.val ∈ ((U : Set X)ᶜ) := h.symm ▸ Set.mem_univ _
    exact hx x.property
  apply (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hC).subset
  intro x hx
  change Scheme.ord f x ≠ 0 at hx
  constructor
  · intro hxU
    exact hx (hfa ▸ Scheme.ord_of_isUnit ha hxU)
  · by_contra hx'
    exact hx (Scheme.ord_eq_zero_of_coheight_neq_one hx' f)

/-- The cycle of orders of vanishing of a rational function. -/
noncomputable def rationalFunctionCycle (f : X.functionField) : AlgebraicCycle X ℤ where
  toFun := Scheme.ord f
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' _ _ :=
    ⟨Set.univ, Filter.univ_mem, by simpa using finite_support_ord f⟩

@[simp]
theorem rationalFunctionCycle_apply (f : X.functionField) (x : X) :
    rationalFunctionCycle f x = Scheme.ord f x := rfl

theorem rationalFunctionCycle_isWeilDivisor (f : X.functionField) :
    (rationalFunctionCycle f).IsWeilDivisor := by
  rw [AlgebraicCycle.isWeilDivisor_iff]
  intro x hx
  by_contra h
  exact hx (Scheme.ord_eq_zero_of_coheight_neq_one h f)

/-- Orders of a nonzero regular section are nonnegative on its domain of definition. -/
theorem rationalFunctionCycle_nonneg_of_section {U : X.Opens} [Nonempty U]
    {r : Γ(X, U)} (hr : r ≠ 0) (x : U) :
    0 ≤ rationalFunctionCycle (X.germToFunctionField U r) (x : X) :=
  Scheme.ord_algebraMap_section_nonneg x hr

/-- The divisor map sends multiplication of rational functions to addition of Weil divisors. -/
noncomputable def principalWeilDivisor :
    Additive X.functionFieldˣ →+ AlgebraicCycle.weilDivisors X ℤ where
  toFun f := ⟨rationalFunctionCycle (f.toMul : X.functionField),
    rationalFunctionCycle_isWeilDivisor _⟩
  map_zero' := by
    apply Subtype.ext
    ext x
    exact congrFun Scheme.ord_one x
  map_add' f g := by
    apply Subtype.ext
    ext x
    exact Scheme.ord_mul f.toMul.ne_zero g.toMul.ne_zero

omit [IsIntegral X] in
/-- The residue-degree-weighted degree of an effective cycle is nonnegative. -/
theorem effectiveCycle_degree_nonneg {Y : Scheme.{u}} (g : X ⟶ Y) (D : AlgebraicCycle X ℤ)
    (hD : ∀ x, 0 ≤ D x) : 0 ≤ AlgebraicCycle.degree g D := by
  rw [AlgebraicCycle.degree_apply]
  exact finsum_nonneg (fun x ↦ nsmul_nonneg (hD x) _)

/-- Weil divisors modulo principal Weil divisors. -/
abbrev WeilDivisorClassGroup :=
  AlgebraicCycle.weilDivisors X ℤ ⧸ (principalWeilDivisor (X := X)).range

end Uniruledness.AppendixA
