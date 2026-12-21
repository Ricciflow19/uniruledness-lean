import Uniruledness.AbelianCover.ToricAmbientGlobalIntersection

/-!
# Intrinsic Cartier intersection on the full geometric Weil divisor class group
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance nefWeilIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance nefWeilProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance nefWeilNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

variable (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

/-- The intrinsic nef intersection with the actual surface of a
codimension-one point. -/
def toricPrimeDivisorNefIntersection (y : toricScheme K) : ToricCurveChowGroup K :=
  if h : coheight y = 1 then toricNefSurfaceChowIntersection K (toricPrimeDivisorSurface K y h) b hb else 0

theorem toricPrimeDivisorNefIntersection_eq (y : toricScheme K) (hy : coheight y = 1) :
    toricPrimeDivisorNefIntersection K b hb y =
      toricNefSurfaceChowIntersection K (toricPrimeDivisorSurface K y hy) b hb := by
  rw [toricPrimeDivisorNefIntersection,dif_pos hy]

private theorem nefIntersection_finite_support (D : AlgebraicCycle (toricScheme K) ℤ) :
    (Function.support (fun y => D y • toricPrimeDivisorNefIntersection K b hb y)).Finite := by
  apply D.finite_support.subset
  intro y hy
  by_contra h
  have h0 : D y = 0 := not_ne_iff.mp (show ¬D y ≠ 0 from h)
  apply hy
  change D y • toricPrimeDivisorNefIntersection K b hb y = 0
  rw [h0,zero_zsmul]

/-- The linear Cartier action on actual divisor cycles, computed by
restriction to each genuine integral prime divisor surface. -/
def toricWeilCycleNefIntersection : AlgebraicCycle (toricScheme K) ℤ →+ ToricCurveChowGroup K where
  toFun D := ∑ᶠ y : toricScheme K, D y • toricPrimeDivisorNefIntersection K b hb y
  map_zero' := by
    change ∑ᶠ y : toricScheme K, (0 : ℤ) • toricPrimeDivisorNefIntersection K b hb y = 0
    simp only [zero_zsmul,finsum_zero]
  map_add' D E := by
    change (∑ᶠ y : toricScheme K, (D y + E y) • toricPrimeDivisorNefIntersection K b hb y) =
      (∑ᶠ y : toricScheme K, D y • toricPrimeDivisorNefIntersection K b hb y) +
        (∑ᶠ y : toricScheme K, E y • toricPrimeDivisorNefIntersection K b hb y)
    simp only [add_zsmul]
    exact finsum_add_distrib (nefIntersection_finite_support K b hb D)
      (nefIntersection_finite_support K b hb E)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic Cartier action kills the principal cycle of every
nonzero rational function on the actual threefold. -/
theorem toricWeilCycleNefIntersection_principal (v : (toricScheme K).functionField) (hv : v ≠ 0) :
    toricWeilCycleNefIntersection K b hb (rationalFunctionCycle v) = 0 := by
  obtain ⟨s,hGeneric,hAvoid⟩ := exists_toricAmbientSection_avoiding_nonunits K v b hb hv
  have hs : schemeGlobalSectionPullback (𝟙 (toricScheme K)) b.toModule s ≠ 0 := by
    apply toricGlobalSectionPullback_ne_zero_of_nonvanishing K (𝟙 (toricScheme K)) b s (genericPoint (toricScheme K))
    exact hGeneric
  let F (y : toricScheme K) := Scheme.ord v y • toricPrimeDivisorNefIntersection K b hb y
  let T := (finite_support_ord v).toFinset
  have hSub : Function.support F ⊆ (↑T : Set (toricScheme K)) := by
    intro y hy
    apply (finite_support_ord v).mem_toFinset.mpr
    change Scheme.ord v y ≠ 0
    intro h0
    exact hy (by dsimp [F]; rw [h0,zero_zsmul])
  change ∑ᶠ y : toricScheme K, F y = 0
  rw [finsum_eq_sum_of_support_subset F hSub]
  rw [Finset.sum_subtype (p := fun y => Scheme.ord v y ≠ 0) T (fun y => (finite_support_ord v).mem_toFinset) F]
  let P (y : ToricAmbientPrincipalSupport K v) : toricGeometricCurveCycles K :=
    toricSurfaceWeilCycleMap K (toricAmbientPrincipalComponent K v y)
      (toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y)
  have hP : ∀ y : ToricAmbientPrincipalSupport K v,
      F y.val = Scheme.ord v y.val • toricCurveChowClass K (P y) := by
    intro y
    dsimp [F,P]
    rw [toricPrimeDivisorNefIntersection_eq K b hb y.val (toricAmbientPrincipalSupport_codimOne K v y)]
    exact congrArg (Scheme.ord v y.val • ·)
      (toricNefSurfaceChowIntersection_section K (toricAmbientPrincipalComponent K v y) b hb s
        (toricAmbientPrincipalComponent_section_ne_zero K v b s hAvoid y))
  simp only [hP,← map_zsmul,← map_sum]
  have hCycle : (∑ y : ToricAmbientPrincipalSupport K v, Scheme.ord v y.val • P y) =
      ⟨toricAmbientPrincipalSectionIntersection K v b s hAvoid,
        toricAmbientPrincipalSectionIntersection_mem_curveCycles K v b s hAvoid⟩ := by
    apply Subtype.ext
    change (toricGeometricCurveCycles K).subtype _ = _
    simp only [map_sum,map_zsmul]
    rfl
  rw [hCycle]
  exact toricAmbientPrincipalSectionIntersection_chow_zero K v b s hs hAvoid hv

/-- Intersection with a nef line descends to the entire geometric
Weil divisor class group, using all principal-divisor relations. -/
def toricNefWeilChowIntersection : WeilDivisorClassGroup (X := toricScheme K) →+ ToricCurveChowGroup K :=
  QuotientAddGroup.lift _ ((toricWeilCycleNefIntersection K b hb).comp
    (AlgebraicCycle.weilDivisors (toricScheme K) ℤ).subtype) (by
      rintro D ⟨v,rfl⟩
      exact AddMonoidHom.mem_ker.mpr (toricWeilCycleNefIntersection_principal K b hb
        (v.toMul : (toricScheme K).functionField) v.toMul.ne_zero))

/-- On a genuine prime divisor the action is precisely the pullback
of the nef line to its actual integral surface. -/
theorem toricWeilCycleNefIntersection_prime (y : toricScheme K) (hy : coheight y = 1) :
    toricWeilCycleNefIntersection K b hb (Function.locallyFinsuppWithin.single y 1) =
      toricNefSurfaceChowIntersection K (toricPrimeDivisorSurface K y hy) b hb := by
  change ∑ᶠ x : toricScheme K, (Function.locallyFinsuppWithin.single y (1 : ℤ)) x •
    toricPrimeDivisorNefIntersection K b hb x = _
  rw [finsum_eq_single _ y]
  · simp [Function.locallyFinsuppWithin.single_apply,toricPrimeDivisorNefIntersection_eq K b hb y hy]
  · intro x hx
    simp [Function.locallyFinsuppWithin.single_apply,hx]

end

end Uniruledness.AbelianCover
