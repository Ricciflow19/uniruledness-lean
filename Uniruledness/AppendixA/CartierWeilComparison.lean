import Uniruledness.AppendixA.PrincipalWeilDivisors

/-!
# From local Cartier equations to Weil divisors

A finite open cover with local rational equations and unit transition ratios
determines the order of a Cartier divisor at each codimension-one point.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry TopologicalSpace

universe u v w

variable (X : Scheme.{u}) [IsIntegral X]

/-- Rational local equations whose ratios are units on overlaps. -/
structure RationalCartierEquations (ι : Type v) where
  opens : ι → X.Opens
  cover : ⨆ i, opens i = ⊤
  equation : ι → X.functionFieldˣ
  unit_ratio : ∀ (i j : ι) (x : X), x ∈ opens i → x ∈ opens j →
    ∃ a : (X.presheaf.stalk x)ˣ,
      algebraMap (X.presheaf.stalk x) X.functionField (a : X.presheaf.stalk x) =
        (equation i : X.functionField) / (equation j : X.functionField)

variable {X} [IsNoetherian X] {ι : Type v} {κ : Type w}

private theorem ord_eq_of_unit_ratio (x : X) (f g : X.functionFieldˣ)
    (h : ∃ a : (X.presheaf.stalk x)ˣ,
      algebraMap (X.presheaf.stalk x) X.functionField (a : X.presheaf.stalk x) =
        (f : X.functionField) / (g : X.functionField)) :
    Scheme.ord (f : X.functionField) x = Scheme.ord (g : X.functionField) x := by
  obtain ⟨a, ha⟩ := h
  have hz := Scheme.ord_algebraMap_eq_zero_of_isUnit a.isUnit
  rw [ha, Scheme.ord_div x f.ne_zero g.ne_zero] at hz
  exact sub_eq_zero.mp hz

namespace RationalCartierEquations

variable (D : RationalCartierEquations X ι)

private theorem exists_chart (x : X) : ∃ i, x ∈ D.opens i := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [D.cover]
  trivial

private noncomputable def orderAt (x : X) : ℤ :=
  Scheme.ord (D.equation (D.exists_chart x).choose : X.functionField) x

private theorem orderAt_eq {i : ι} {x : X} (hx : x ∈ D.opens i) :
    D.orderAt x = Scheme.ord (D.equation i : X.functionField) x :=
  ord_eq_of_unit_ratio x _ _
    (D.unit_ratio _ i x (D.exists_chart x).choose_spec hx)

/-- The orders of the local equations define a finite Weil cycle. -/
noncomputable def toCycle [Finite ι] : AlgebraicCycle X ℤ where
  toFun := D.orderAt
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [Set.univ_inter]
    apply (Set.finite_iUnion (fun i : ι ↦ finite_support_ord (D.equation i : X.functionField))).subset
    intro y hy
    exact Set.mem_iUnion.mpr ⟨(D.exists_chart y).choose, hy⟩

theorem toCycle_apply [Finite ι] {i : ι} {x : X} (hx : x ∈ D.opens i) :
    D.toCycle x = Scheme.ord (D.equation i : X.functionField) x :=
  D.orderAt_eq hx

/-- The Weil divisor associated with the local equations. -/
noncomputable def toWeilDivisor [Finite ι] : AlgebraicCycle.weilDivisors X ℤ := by
  refine ⟨D.toCycle, ?_⟩
  rw [AlgebraicCycle.mem_weilDivisors]
  intro x hx
  obtain ⟨i, hi⟩ := D.exists_chart x
  by_contra h
  exact hx ((D.toCycle_apply hi).trans (Scheme.ord_eq_zero_of_coheight_neq_one h _))

/-- Changing the open cover and replacing equations by unit multiples preserves the Weil divisor. -/
theorem toWeilDivisor_eq [Finite ι] [Finite κ] (E : RationalCartierEquations X κ)
    (h : ∀ (i : ι) (j : κ) (x : X), x ∈ D.opens i → x ∈ E.opens j →
      ∃ a : (X.presheaf.stalk x)ˣ,
        algebraMap (X.presheaf.stalk x) X.functionField (a : X.presheaf.stalk x) =
          (D.equation i : X.functionField) / (E.equation j : X.functionField)) :
    D.toWeilDivisor = E.toWeilDivisor := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  obtain ⟨i, hi⟩ := D.exists_chart x
  obtain ⟨j, hj⟩ := E.exists_chart x
  change D.toCycle x = E.toCycle x
  rw [D.toCycle_apply hi, E.toCycle_apply hj]
  exact ord_eq_of_unit_ratio x _ _ (h i j x hi hj)

/-- A Cartier divisor is effective if its local equations are regular at every point. -/
def IsEffective : Prop :=
  ∀ (i : ι) (x : X), x ∈ D.opens i →
    ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a =
      (D.equation i : X.functionField)

/-- An effective Cartier divisor gives an effective cycle. -/
theorem toCycle_nonneg [Finite ι] (h : D.IsEffective) (x : X) : 0 ≤ D.toCycle x := by
  obtain ⟨i, hi⟩ := D.exists_chart x
  obtain ⟨a, ha⟩ := h i x hi
  have hne : a ≠ 0 := by
    intro hz
    exact (D.equation i).ne_zero (by simpa [hz] using ha.symm)
  rw [D.toCycle_apply hi, ← ha]
  exact Scheme.ord_algebraMap_nonneg hne

/-- The cycle of a regular Cartier divisor has nonnegative degree. -/
theorem degree_nonneg [Finite ι] {Y : Scheme.{u}} (g : X ⟶ Y)
    (h : D.IsEffective) : 0 ≤ AlgebraicCycle.degree g D.toCycle :=
  effectiveCycle_degree_nonneg g D.toCycle (D.toCycle_nonneg h)

/-- The divisor class of the Weil divisor determined by the Cartier equations. -/
noncomputable def toWeilClass [Finite ι] : WeilDivisorClassGroup (X := X) :=
  QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range D.toWeilDivisor

/-- A common rational rescaling changes the associated Weil divisor by a principal divisor. -/
theorem toWeilDivisor_eq_add_principal [Finite ι] [Finite κ] (E : RationalCartierEquations X κ)
    (f : X.functionFieldˣ)
    (h : ∀ (i : ι) (j : κ) (x : X), x ∈ D.opens i → x ∈ E.opens j →
      ∃ a : (X.presheaf.stalk x)ˣ,
        algebraMap (X.presheaf.stalk x) X.functionField (a : X.presheaf.stalk x) =
          (D.equation i : X.functionField) /
            ((f * E.equation j : X.functionFieldˣ) : X.functionField)) :
    D.toWeilDivisor = E.toWeilDivisor + principalWeilDivisor (Additive.ofMul f) := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  obtain ⟨i, hi⟩ := D.exists_chart x
  obtain ⟨j, hj⟩ := E.exists_chart x
  have hOrd := ord_eq_of_unit_ratio x (D.equation i) (f * E.equation j) (h i j x hi hj)
  rw [Units.val_mul, Scheme.ord_mul f.ne_zero (E.equation j).ne_zero] at hOrd
  change D.toCycle x = E.toCycle x + Scheme.ord (f : X.functionField) x
  rw [D.toCycle_apply hi, E.toCycle_apply hj, hOrd, add_comm]

/-- Rationally rescaled Cartier equations have the same Weil divisor class. -/
theorem toWeilClass_eq_of_rational_rescaling [Finite ι] [Finite κ] (E : RationalCartierEquations X κ)
    (f : X.functionFieldˣ)
    (h : ∀ (i : ι) (j : κ) (x : X), x ∈ D.opens i → x ∈ E.opens j →
      ∃ a : (X.presheaf.stalk x)ˣ,
        algebraMap (X.presheaf.stalk x) X.functionField (a : X.presheaf.stalk x) =
          (D.equation i : X.functionField) /
            ((f * E.equation j : X.functionFieldˣ) : X.functionField)) :
    D.toWeilClass = E.toWeilClass := by
  symm
  unfold toWeilClass
  apply (QuotientAddGroup.mk'_eq_mk' (principalWeilDivisor (X := X)).range).mpr
  exact ⟨principalWeilDivisor (Additive.ofMul f), ⟨Additive.ofMul f, rfl⟩,
    (D.toWeilDivisor_eq_add_principal E f h).symm⟩

end RationalCartierEquations

end Uniruledness.AppendixA
