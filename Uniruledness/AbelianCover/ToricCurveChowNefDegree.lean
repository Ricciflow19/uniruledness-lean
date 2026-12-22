import Uniruledness.AbelianCover.ToricCurveDegreeInvariance

/-!
# Intrinsic nef degree descends to the full actual curve Chow group
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA Classical
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

local instance curveChowDegreeCompact : CompactSpace (toricScheme K) := toricScheme_compactSpace K

/-- The nef degree of the integral curve represented by a generic
point, extended by zero at other points. -/
def toricCurvePointNefDegree (x : toricScheme K) : ℤ :=
  if h : toricCurvePoint K x then toricClosedCurveNefDegree K h.choose b hb else 0

theorem toricCurvePointNefDegree_eq (C : ToricIntegralClosedCurve K) :
    toricCurvePointNefDegree K b hb (C.genericImage K) = toricClosedCurveNefDegree K C b hb := by
  have hc : toricCurvePoint K (C.genericImage K) := ⟨C,rfl⟩
  rw [toricCurvePointNefDegree,dif_pos hc]
  exact toricClosedCurveNefDegree_eq_of_genericImage K b hb hc.choose C hc.choose_spec

/-- The linear pairing of an actual algebraic cycle with the
intrinsic nef degrees of its curve points. -/
def toricCurveCycleNefDegree : AlgebraicCycle (toricScheme K) ℤ →+ ℤ where
  toFun D := ∑ᶠ x : toricScheme K, D x * toricCurvePointNefDegree K b hb x
  map_zero' := by
    change ∑ᶠ x : toricScheme K, (0 : ℤ) * toricCurvePointNefDegree K b hb x = 0
    simp only [zero_mul,finsum_zero]
  map_add' D E := by
    change (∑ᶠ x : toricScheme K, (D x + E x) * toricCurvePointNefDegree K b hb x) =
      (∑ᶠ x : toricScheme K, D x * toricCurvePointNefDegree K b hb x) +
        (∑ᶠ x : toricScheme K, E x * toricCurvePointNefDegree K b hb x)
    simp only [add_mul]
    exact finsum_add_distrib (D.finite_support.subset (Function.support_mul_subset_left _ _))
      (E.finite_support.subset (Function.support_mul_subset_left _ _))

theorem toricCurveCycleNefDegree_curve (C : ToricIntegralClosedCurve K) :
    toricCurveCycleNefDegree K b hb (toricIntegralCurveCycle K C).val =
      toricClosedCurveNefDegree K C b hb := by
  change ∑ᶠ x : toricScheme K,
    (Function.locallyFinsuppWithin.single (C.genericImage K) (1 : ℤ)) x *
      toricCurvePointNefDegree K b hb x = _
  rw [finsum_eq_single _ (C.genericImage K)]
  · simp [Function.locallyFinsuppWithin.single_apply, toricCurvePointNefDegree_eq]
  · intro x hx
    simp [Function.locallyFinsuppWithin.single_apply,hx]

variable (S : ToricIntegralClosedSurface K)

local instance surfaceNefDegreeIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceNefDegreeNoetherian : IsNoetherian S.toScheme := S.noetherian
local instance surfaceNefDegreeClosed : IsClosedImmersion S.inclusion := S.closedImmersion

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic nef pairing vanishes on every genuine surface
principal cycle. -/
theorem toricCurveCycleNefDegree_surface_principal (v : S.toScheme.functionField) :
    toricCurveCycleNefDegree K b hb (toricSurfacePrincipalCycle K S v) = 0 := by
  classical
  let j := S.inclusion
  let d := toricCurvePointNefDegree K b hb
  let F (x : S.toScheme) := Scheme.ord v x * d (j x)
  have hF : (Function.support F).Finite :=
    (finite_support_ord v).subset (Function.support_mul_subset_left _ _)
  have hPoint (y : toricScheme K) :
      toricSurfacePrincipalCycle K S v y * d y = ∑ᶠ x : j ⁻¹' {y}, F x.val := by
    change AlgebraicCycle.map j (fun _ => ()) (fun _ => ()) (rationalFunctionCycle v) y * d y = _
    by_cases hr : y ∈ Set.range j
    · obtain ⟨x,rfl⟩ := hr
      rw [closedImmersion_cycle_map_apply_image j (residueDegree_one_closedImmersion j),
        finsum_set_coe_eq_finsum_mem]
      have hPre : j ⁻¹' {j x} = ({x} : Set S.toScheme) := by
        ext z
        exact j.isClosedEmbedding.injective.eq_iff
      rw [hPre,finsum_mem_singleton]
      rfl
    · rw [closedImmersion_cycle_map_apply_outside j _ y hr,zero_mul]
      have hPre : j ⁻¹' {y} = (∅ : Set S.toScheme) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hr ⟨x,hx⟩
      rw [finsum_set_coe_eq_finsum_mem,hPre]
      simp
  change ∑ᶠ y : toricScheme K, toricSurfacePrincipalCycle K S v y * d y = 0
  simp_rw [hPoint]
  rw [finsum_over_fibers_of_finite_support j F hF]
  let T := (finite_support_ord v).toFinset
  have hSub : Function.support F ⊆ (↑T : Set S.toScheme) := by
    intro x hx
    exact (Set.Finite.mem_toFinset (finite_support_ord v)).mpr ((Function.support_mul_subset_left _ _) hx)
  rw [finsum_eq_sum_of_support_subset F hSub]
  rw [Finset.sum_subtype (p := fun x => Scheme.ord v x ≠ 0) T
    (fun x => (finite_support_ord v).mem_toFinset) F]
  calc
    _ = ∑ y : ToricSurfacePrincipalSupport K S v, Scheme.ord v y.val *
        toricClosedCurveNefDegree K (toricSurfaceComponent K S (toricSurfacePrincipalPoint K S v y)) b hb := by
      apply Finset.sum_congr rfl
      intro y hy
      let p := toricSurfacePrincipalPoint K S v y
      have hGen : (toricSurfaceComponent K S p).genericImage K = S.inclusion y.val :=
        S.pointCurve_genericImage K y.val p.property
      change Scheme.ord v y.val * d (S.inclusion y.val) = _
      rw [← hGen]
      exact congrArg (Scheme.ord v y.val * ·)
        (toricCurvePointNefDegree_eq K b hb (toricSurfaceComponent K S p))
    _ = 0 := toricSurfacePrincipalCurveDegrees_sum_zero K S v b hb

/-- All actual rational-equivalence relations lie in the kernel. -/
theorem toricCurveRationalRelations_le_nefDegree_kernel :
    toricCurveRationalRelations K ≤ (toricCurveCycleNefDegree K b hb).ker := by
  rw [toricCurveRationalRelations,AddSubgroup.closure_le]
  rintro _ ⟨S,v,rfl⟩
  exact AddMonoidHom.mem_ker.mpr (toricCurveCycleNefDegree_surface_principal K b hb S v)

/-- The intrinsic nef degree on the full geometric curve Chow group. -/
def toricCurveChowNefDegree : ToricCurveChowGroup K →+ ℤ :=
  QuotientAddGroup.lift _
    ((toricCurveCycleNefDegree K b hb).comp (toricGeometricCurveCycles K).subtype)
    (by intro D hD; exact toricCurveRationalRelations_le_nefDegree_kernel K b hb hD)

@[simp]
theorem toricCurveChowNefDegree_class (C : ToricIntegralClosedCurve K) :
    toricCurveChowNefDegree K b hb (toricCurveChowClass K (toricIntegralCurveCycle K C)) =
      toricClosedCurveNefDegree K C b hb :=
  toricCurveCycleNefDegree_curve K b hb C

end

end Uniruledness.AbelianCover
