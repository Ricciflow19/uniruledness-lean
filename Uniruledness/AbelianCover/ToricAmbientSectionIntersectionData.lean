import Uniruledness.AbelianCover.ToricSurfaceWeilChowMap

/-!
# Proper intersections of a nef section with a rational function
on the actual toric threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance ambientSectionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance ambientSectionProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance ambientSectionNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

variable (v : (toricScheme K).functionField) (b : ToricLineBundle K)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Choose a common nef section avoiding the nonunit locus of a
rational function in codimension one on the actual toric scheme. -/
theorem exists_toricAmbientSection_avoiding_nonunits
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z) (hv : v ≠ 0) :
    ∃ s : Γ(b.toModule,⊤),
      toricSectionNonvanishesAt K b s (genericPoint (toricScheme K)) ∧
      ∀ y : toricScheme K, coheight y = 1 → ¬rationalFunctionUnitAt v y →
        toricSectionNonvanishesAt K b s y := by
  classical
  let T := insert (genericPoint (toricScheme K))
    (rationalFunction_nonunit_codimOne_finite v hv).toFinset
  obtain ⟨s,hs⟩ := exists_toricNefSection_nonvanishing K b hb T
  refine ⟨s,hs _ (Finset.mem_insert_self _ _),?_⟩
  intro y hy hBad
  exact hs _ (Finset.mem_insert_of_mem ((rationalFunction_nonunit_codimOne_finite v hv).mem_toFinset.mpr ⟨hy,hBad⟩))

variable (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback (𝟙 (toricScheme K)) b.toModule s ≠ 0)

private abbrev ambientCartier := toricPulledBackSectionCartier K (𝟙 (toricScheme K)) b s hs

/-- The finite set of true prime divisors of a principal cycle. -/
abbrev ToricAmbientPrincipalSupport := {y : toricScheme K // Scheme.ord v y ≠ 0}

instance toricAmbientPrincipalSupport_fintype : Fintype (ToricAmbientPrincipalSupport K v) :=
  (finite_support_ord v).fintype

theorem toricAmbientPrincipalSupport_codimOne (y : ToricAmbientPrincipalSupport K v) :
    coheight y.val = 1 := by
  by_contra h
  exact y.property (Scheme.ord_eq_zero_of_coheight_neq_one h v)

theorem toricAmbientPrincipalSupport_nonunit (y : ToricAmbientPrincipalSupport K v) :
    ¬rationalFunctionUnitAt v y.val := by
  rintro ⟨u,hu⟩
  exact y.property ((congrArg (fun f : (toricScheme K).functionField => Scheme.ord f y.val) hu).symm.trans
    (Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit))

/-- The finite set of components of the common effective Cartier divisor. -/
abbrev ToricAmbientSectionSupport := {y : toricScheme K // (ambientCartier K b s hs).toCycle y ≠ 0}

instance toricAmbientSectionSupport_fintype : Fintype (ToricAmbientSectionSupport K b s hs) :=
  (ambientCartier K b s hs).toCycle.finite_support.fintype

theorem toricAmbientSectionSupport_codimOne (y : ToricAmbientSectionSupport K b s hs) :
    coheight y.val = 1 := by
  by_contra h
  exact y.property ((toricSectionLocalEquation_cycle K (𝟙 (toricScheme K)) b s hs y.val).trans
    (Scheme.ord_eq_zero_of_coheight_neq_one h _))

variable (hAvoid : ∀ y : toricScheme K, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s y)

include hAvoid in
theorem toricAmbientSectionSupport_unit (y : ToricAmbientSectionSupport K b s hs) :
    rationalFunctionUnitAt v y.val := by
  by_contra h
  exact y.property (toricPulledBackSectionCartier_zero_of_nonvanishing K (𝟙 (toricScheme K)) b s hs y.val
    (hAvoid y.val (toricAmbientSectionSupport_codimOne K b s hs y) h))

/-- The chosen genuine integral closed surface associated with a
codimension-one point in the principal divisor. -/
def toricAmbientPrincipalComponent (y : ToricAmbientPrincipalSupport K v) :
    ToricIntegralClosedSurface K :=
  toricPrimeDivisorSurface K y.val (toricAmbientPrincipalSupport_codimOne K v y)

/-- The chosen genuine integral closed surface associated with a
codimension-one point in the common section divisor. -/
def toricAmbientSectionComponent (y : ToricAmbientSectionSupport K b s hs) :
    ToricIntegralClosedSurface K :=
  toricPrimeDivisorSurface K y.val (toricAmbientSectionSupport_codimOne K b s hs y)

include hAvoid in
theorem toricAmbientPrincipalComponent_section_ne_zero (y : ToricAmbientPrincipalSupport K v) :
    schemeGlobalSectionPullback (toricAmbientPrincipalComponent K v y).inclusion b.toModule s ≠ 0 := by
  let S := toricAmbientPrincipalComponent K v y
  letI := S.integral
  apply toricGlobalSectionPullback_ne_zero_of_nonvanishing K S.inclusion b s (genericPoint S.toScheme)
  change toricSectionNonvanishesAt K b s (S.inclusion (genericPoint S.toScheme))
  have hGeneric : S.inclusion (genericPoint S.toScheme) = y.val :=
    toricPrimeDivisorSurface_generic K y.val (toricAmbientPrincipalSupport_codimOne K v y)
  rw [hGeneric]
  exact hAvoid y.val (toricAmbientPrincipalSupport_codimOne K v y) (toricAmbientPrincipalSupport_nonunit K v y)

include hAvoid in
/-- The common section divisor restricted to each actual principal
divisor component. -/
def toricAmbientPrincipalComponent_sectionWeil (y : ToricAmbientPrincipalSupport K v) :
    AlgebraicCycle.weilDivisors (toricAmbientPrincipalComponent K v y).toScheme ℤ := by
  let S := toricAmbientPrincipalComponent K v y
  letI := S.integral
  letI := S.noetherian
  exact (toricPulledBackSectionCartier K S.inclusion b s
    (toricAmbientPrincipalComponent_section_ne_zero K v b s hAvoid y)).toWeilDivisor

include hAvoid in
/-- A rational function on each actual surface component of the
common section. -/
def toricAmbientSectionComponent_rationalFunction (y : ToricAmbientSectionSupport K b s hs) :
    let S := toricAmbientSectionComponent K b s hs y
    letI := S.integral
    S.toScheme.functionField := by
  let S := toricAmbientSectionComponent K b s hs y
  letI := S.integral
  exact rationalFunctionClosedRestriction S.inclusion v (by
    have hGeneric : S.inclusion (genericPoint S.toScheme) = y.val :=
      toricPrimeDivisorSurface_generic K y.val (toricAmbientSectionSupport_codimOne K b s hs y)
    rw [hGeneric]
    exact toricAmbientSectionSupport_unit K v b s hs hAvoid y)

include hAvoid in
theorem toricAmbientSectionComponent_rationalFunction_ne_zero (y : ToricAmbientSectionSupport K b s hs) :
    let S := toricAmbientSectionComponent K b s hs y
    letI := S.integral
    toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y ≠ 0 := by
  let S := toricAmbientSectionComponent K b s hs y
  letI := S.integral
  exact rationalFunctionClosedRestriction_ne_zero _ _ _

end

end Uniruledness.AbelianCover
