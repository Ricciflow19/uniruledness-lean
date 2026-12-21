import Uniruledness.AbelianCover.ToricIntegralClosedSurface
import Uniruledness.AbelianCover.ToricZeroChowEquiv

/-!
# One-cycles and rational equivalences on the actual toric scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The generic image of an actual integral closed curve. -/
def ToricIntegralClosedCurve.genericImage (C : ToricIntegralClosedCurve K) : toricScheme K :=
  letI := C.integral
  C.inclusion (genericPoint C.toScheme)

/-- A point representing a genuine integral closed curve. -/
def toricCurvePoint (x : toricScheme K) : Prop :=
  ∃ C : ToricIntegralClosedCurve K, C.genericImage K = x

/-- The subgroup of actual algebraic one-cycles. -/
def toricGeometricCurveCycles : AddSubgroup (AlgebraicCycle (toricScheme K) ℤ) where
  carrier := {D | ∀ x : toricScheme K, D x ≠ 0 → toricCurvePoint K x}
  zero_mem' := by
    intro x hx
    exact (hx rfl).elim
  add_mem' := by
    intro D E hD hE x hx
    by_cases hd : D x = 0
    · apply hE x
      intro he
      apply hx
      change D x + E x = 0
      rw [hd,he,add_zero]
    · exact hD x hd
  neg_mem' := by
    intro D hD x hx
    apply hD x
    intro he
    apply hx
    change -D x = 0
    rw [he,neg_zero]

open Classical in
/-- The fundamental one-cycle of a genuine integral closed curve. -/
def toricIntegralCurveCycle (C : ToricIntegralClosedCurve K) :
    toricGeometricCurveCycles K :=
  ⟨Function.locallyFinsuppWithin.single (C.genericImage K) 1, by
    intro y hy
    by_cases h : y = C.genericImage K
    · exact ⟨C,h.symm⟩
    · exact (hy (by simp [Function.locallyFinsuppWithin.single_apply,h])).elim⟩

/-- The pushforward of a principal divisor on an arbitrary actual
integral closed surface. -/
def toricSurfacePrincipalCycle (S : ToricIntegralClosedSurface K) :
    (letI := S.integral; S.toScheme.functionField) → AlgebraicCycle (toricScheme K) ℤ := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  intro v
  exact AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) (rationalFunctionCycle v)

set_option maxHeartbeats 10000000 in
/-- Principal divisors of all integral closed surfaces push to
actual algebraic one-cycles. -/
theorem toricSurfacePrincipalCycle_mem_curveCycles (S : ToricIntegralClosedSurface K)
    (v : letI := S.integral; S.toScheme.functionField) :
    toricSurfacePrincipalCycle K S v ∈ toricGeometricCurveCycles K := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  intro y hy
  by_cases h : y ∈ Set.range S.inclusion
  · obtain ⟨x,rfl⟩ := h
    have hCoeff : toricSurfacePrincipalCycle K S v (S.inclusion x) = Scheme.ord v x :=
      closedImmersion_cycle_map_apply_image S.inclusion
        (residueDegree_one_closedImmersion S.inclusion) (rationalFunctionCycle v) x
    have hx : coheight x = 1 := by
      by_contra hne
      exact hy (hCoeff.trans (Scheme.ord_eq_zero_of_coheight_neq_one hne v))
    exact ⟨S.pointCurve K x hx,S.pointCurve_genericImage K x hx⟩
  · exact (hy (closedImmersion_cycle_map_apply_outside S.inclusion
      (rationalFunctionCycle v) y h)).elim

/-- The full group of rational equivalences of one-cycles, from
principal divisors on every actual integral closed surface. -/
def toricCurveRationalRelations : AddSubgroup (AlgebraicCycle (toricScheme K) ℤ) :=
  AddSubgroup.closure {D | ∃ S : ToricIntegralClosedSurface K,
    letI := S.integral
    ∃ v : S.toScheme.functionField, D = toricSurfacePrincipalCycle K S v}

/-- Every rational equivalence is an actual algebraic one-cycle. -/
theorem toricCurveRationalRelations_le_curveCycles :
    toricCurveRationalRelations K ≤ toricGeometricCurveCycles K := by
  rw [toricCurveRationalRelations,AddSubgroup.closure_le]
  rintro _ ⟨S,v,rfl⟩
  exact toricSurfacePrincipalCycle_mem_curveCycles K S v

/-- The full Chow group of one-cycles of the toric threefold. -/
abbrev ToricCurveChowGroup :=
  toricGeometricCurveCycles K ⧸
    (toricCurveRationalRelations K).comap (toricGeometricCurveCycles K).subtype

/-- The class of an actual algebraic cycle modulo rational equivalence. -/
def toricCurveChowClass : toricGeometricCurveCycles K →+ ToricCurveChowGroup K :=
  QuotientAddGroup.mk' _

/-- All principal divisors on integral closed surfaces represent zero
in the full Chow group of one-cycles. -/
theorem toricSurfacePrincipalCycle_chowClass_zero (S : ToricIntegralClosedSurface K)
    (v : letI := S.integral; S.toScheme.functionField) :
    toricCurveChowClass K
      ⟨toricSurfacePrincipalCycle K S v,toricSurfacePrincipalCycle_mem_curveCycles K S v⟩ = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨S,v,rfl⟩

end

end Uniruledness.AbelianCover
