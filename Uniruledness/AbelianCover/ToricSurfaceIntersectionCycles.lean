import Uniruledness.AbelianCover.ToricSurfaceCurveComponents

/-!
# The two geometric intersection zero-cycles on the actual surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K)

local instance surfaceCycleIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceCycleNoetherian : IsNoetherian S.toScheme := S.noetherian

variable (v : S.toScheme.functionField)

/-- The finite support of the actual principal divisor. -/
abbrev ToricSurfacePrincipalSupport := {y : S.toScheme // Scheme.ord v y ≠ 0}

instance toricSurfacePrincipalSupport_fintype :
    Fintype (ToricSurfacePrincipalSupport K S v) :=
  (finite_support_ord v).fintype

def toricSurfacePrincipalPoint (y : ToricSurfacePrincipalSupport K S v) :
    ToricSurfaceCurvePoint K S :=
  ⟨y.val,by
    by_contra h
    exact y.property (Scheme.ord_eq_zero_of_coheight_neq_one h v)⟩

/-- Every component of the principal divisor is a nonunit point. -/
theorem toricSurfacePrincipalPoint_nonunit (y : ToricSurfacePrincipalSupport K S v) :
    ¬rationalFunctionUnitAt v y.val := by
  rintro ⟨u,hu⟩
  exact y.property ((congrArg (fun f : S.toScheme.functionField => Scheme.ord f y.val) hu).symm.trans
    (Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit))

variable (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0)

private abbrev D := toricPulledBackSectionCartier K S.inclusion b s hs

/-- The finite support of the actual effective section divisor. -/
abbrev ToricSurfaceSectionSupport := {y : S.toScheme // (D K S b s hs).toCycle y ≠ 0}

instance toricSurfaceSectionSupport_fintype :
    Fintype (ToricSurfaceSectionSupport K S b s hs) :=
  (D K S b s hs).toCycle.finite_support.fintype

def toricSurfaceSectionPoint (y : ToricSurfaceSectionSupport K S b s hs) :
    ToricSurfaceCurvePoint K S :=
  ⟨y.val,by
    by_contra h
    exact y.property ((toricSectionLocalEquation_cycle K S.inclusion b s hs y.val).trans
      (Scheme.ord_eq_zero_of_coheight_neq_one h _))⟩

variable (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))

include hAvoid in
/-- The rational function is a unit at every component point of the
chosen effective section divisor. -/
theorem toricSurfaceSectionSupport_unit (y : ToricSurfaceSectionSupport K S b s hs) :
    rationalFunctionUnitAt v y.val := by
  by_contra h
  exact y.property
    (toricPulledBackSectionCartier_zero_of_nonvanishing K S.inclusion b s hs y.val
      (hAvoid y.val (toricSurfaceSectionPoint K S b s hs y).property h))

include hAvoid in
/-- The common section remains nonzero on every actual component of
the original principal divisor. -/
theorem toricSurfacePrincipalComponent_section_ne_zero (y : ToricSurfacePrincipalSupport K S v) :
    schemeGlobalSectionPullback
      (toricSurfaceComponentInclusion K S (toricSurfacePrincipalPoint K S v y) ≫ S.inclusion)
      b.toModule s ≠ 0 := by
  let p := toricSurfacePrincipalPoint K S v y
  let C := toricSurfaceComponentScheme K S p
  let c := toricSurfaceComponentInclusion K S p
  apply toricGlobalSectionPullback_ne_zero_of_nonvanishing K (c ≫ S.inclusion) b s (genericPoint C)
  change toricSectionNonvanishesAt K b s (S.inclusion (c (genericPoint C)))
  rw [toricSurfaceComponentInclusion_generic]
  exact hAvoid y.val p.property (toricSurfacePrincipalPoint_nonunit K S v y)

include hAvoid in
/-- The actual Cartier zero-cycle on a principal-divisor component. -/
def toricSurfacePrincipalComponent_sectionCycle (y : ToricSurfacePrincipalSupport K S v) :
    AlgebraicCycle (toricSurfaceComponentScheme K S (toricSurfacePrincipalPoint K S v y)) ℤ :=
  let c := toricSurfaceComponentInclusion K S (toricSurfacePrincipalPoint K S v y)
  (toricPulledBackSectionCartier K (c ≫ S.inclusion) b s
    (toricSurfacePrincipalComponent_section_ne_zero K S v b s hAvoid y)).toCycle

include hAvoid in
/-- A nonzero rational function on each actual component of the
section divisor, obtained by restriction of the original function. -/
def toricSurfaceSectionComponent_rationalFunction
    (y : ToricSurfaceSectionSupport K S b s hs) :
    (toricSurfaceComponentScheme K S (toricSurfaceSectionPoint K S b s hs y)).functionField :=
  let p := toricSurfaceSectionPoint K S b s hs y
  let C := toricSurfaceComponentScheme K S p
  let c := toricSurfaceComponentInclusion K S p
  rationalFunctionClosedRestriction c v (by
    rw [toricSurfaceComponentInclusion_generic]
    exact toricSurfaceSectionSupport_unit K S v b s hs hAvoid y)

include hAvoid in
theorem toricSurfaceSectionComponent_rationalFunction_ne_zero
    (y : ToricSurfaceSectionSupport K S b s hs) :
    toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y ≠ 0 :=
  rationalFunctionClosedRestriction_ne_zero _ _ _

include hAvoid in
/-- Intersect the principal divisor with the common section by
summing the pushed-forward section cycles of its components. -/
def toricSurfacePrincipalSectionIntersection : AlgebraicCycle S.toScheme ℤ :=
  ∑ y : ToricSurfacePrincipalSupport K S v,
    Scheme.ord v y.val • AlgebraicCycle.map
      (toricSurfaceComponentInclusion K S (toricSurfacePrincipalPoint K S v y)) (fun _ => ()) (fun _ => ())
      (toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid y)

include hAvoid in
/-- Intersect in the other order by taking the pushed-forward
principal divisor of the restricted rational function on every
component of the common section. -/
def toricSurfaceSectionPrincipalIntersection : AlgebraicCycle S.toScheme ℤ :=
  ∑ y : ToricSurfaceSectionSupport K S b s hs,
    (D K S b s hs).toCycle y.val • AlgebraicCycle.map
      (toricSurfaceComponentInclusion K S (toricSurfaceSectionPoint K S b s hs y)) (fun _ => ()) (fun _ => ())
      (rationalFunctionCycle (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y))

end

end Uniruledness.AbelianCover
