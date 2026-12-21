import Uniruledness.AbelianCover.ToricSurfaceIntersectionLocalTerms
import Uniruledness.AbelianCover.FiniteSupportIntersectionSum

/-!
# Compare actual component cycle coefficients with the local sums
-/ 

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K)

local instance surfaceLocalSumIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceLocalSumNoetherian : IsNoetherian S.toScheme := S.noetherian

variable (v : S.toScheme.functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0)
    (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))

private abbrev surfaceSectionDivisorForSum := toricPulledBackSectionCartier K S.inclusion b s hs

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of the geometric intersection with the principal
cycle is the local sum over height-one primes containing the
numerator or denominator of the rational function. -/
theorem toricSurfacePrincipalSectionIntersection_apply_localSum
    (x : S.toScheme) (hx : IsClosed ({x} : Set S.toScheme))
    (f g : S.toScheme.presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0)
    (hRatio : algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField f /
      algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField g = v) :
    toricSurfacePrincipalSectionIntersection K S v b s hAvoid x =
      ∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
        Scheme.ord v (S.toScheme.fromSpecStalk x p) *
          primeQuotientElementOrder p (toricSectionLocalEquation K S.inclusion b s x) := by
  let R := S.toScheme.presheaf.stalk x
  let j : PrimeSpectrum R → S.toScheme := fun p => S.toScheme.fromSpecStalk x p
  letI := schemeLocalSpectrum_isPreimmersion x
  have hj : Function.Injective j := (IsPreimmersion.isEmbedding (S.toScheme.fromSpecStalk x)).injective
  let T := heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg
  let m (y : S.toScheme) := Scheme.ord v y
  let L (y : ToricSurfacePrincipalSupport K S v) :=
    m y.val * AlgebraicCycle.map
      (toricSurfaceComponentInclusion K S (toricSurfacePrincipalPoint K S v y)) (fun _ => ()) (fun _ => ())
      (toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid y) x
  let F (p : PrimeSpectrum R) :=
    m (j p) * primeQuotientElementOrder p (toricSectionLocalEquation K S.inclusion b s x)
  have hCycle : toricSurfacePrincipalSectionIntersection K S v b s hAvoid x =
      ∑ y : ToricSurfacePrincipalSupport K S v, L y := by
    simp only [toricSurfacePrincipalSectionIntersection,Function.locallyFinsuppWithin.coe_sum,
      Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul,L,m]
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hCycle]
  apply finiteSupport_sum_eq_local_sum j hj T m L F
  · intro p hp h
    change m (j p) * primeQuotientElementOrder p (toricSectionLocalEquation K S.inclusion b s x) =
      m (j p) * AlgebraicCycle.map
        (toricSurfaceComponentInclusion K S (toricSurfacePrincipalPoint K S v ⟨j p,h⟩)) (fun _ => ()) (fun _ => ())
        (toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid ⟨j p,h⟩) x
    rw [toricSurfacePrincipalComponent_localTerm K S v b s hAvoid ⟨j p,h⟩ x hx p rfl]
  · intro p hp h
    dsimp [F]
    rw [h,zero_mul]
  · intro y hy
    let q := toricSurfacePrincipalPoint K S v y
    let c := toricSurfaceComponentInclusion K S q
    by_cases hRange : x ∈ Set.range c
    · have hSpec : y.val ⤳ x := (toricSurfaceComponent_mem_range_iff K S q x).mp hRange
      have hY : y.val ∈ Set.range j := by
        change y.val ∈ Set.range (S.toScheme.fromSpecStalk x)
        rw [Scheme.range_fromSpecStalk]
        exact hSpec
      obtain ⟨p,hp⟩ := hY
      have hp1 : p.asIdeal.height = 1 := by
        rw [schemeLocalSpectrum_height]
        change coheight (j p) = 1
        rw [hp]
        exact q.property
      have hpT : p ∈ T := by
        by_contra hNot
        have hf' : f ∉ p.asIdeal := fun h => hNot (Finset.mem_union_left _
          ((mem_heightOnePrimesContaining f hf p).mpr ⟨hp1,h⟩))
        have hg' : g ∉ p.asIdeal := fun h => hNot (Finset.mem_union_right _
          ((mem_heightOnePrimesContaining g hg p).mpr ⟨hp1,h⟩))
        have hZero := schemeLocalSpectrum_fraction_order_eq_zero_of_notMem x p hp1 f g hf hg hf' hg'
        rw [hRatio] at hZero
        change Scheme.ord v (j p) = 0 at hZero
        exact y.property ((congrArg (Scheme.ord v) hp).symm.trans hZero)
      exact (hy ⟨p,hpT,hp⟩).elim
    · change m y.val * AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
        (toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid y) x = 0
      rw [closedImmersion_cycle_map_apply_outside c _ x hRange,mul_zero]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of the reversed geometric intersection equals
the local sum over the components of the common section divisor. -/
theorem toricSurfaceSectionPrincipalIntersection_apply_localSum
    (x : S.toScheme) (hx : IsClosed ({x} : Set S.toScheme))
    (f g : S.toScheme.presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0)
    (hRatio : algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField f /
      algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField g = v)
    (hAvoidLocal : ∀ p ∈ heightOnePrimesContaining (toricSectionLocalEquation K S.inclusion b s x)
      (toricSectionLocalEquation_ne_zero K S.inclusion b s hs x), f ∉ p.asIdeal ∧ g ∉ p.asIdeal) :
    toricSurfaceSectionPrincipalIntersection K S v b s hs hAvoid x =
      ∑ p ∈ heightOnePrimesContaining (toricSectionLocalEquation K S.inclusion b s x)
        (toricSectionLocalEquation_ne_zero K S.inclusion b s hs x),
        (surfaceSectionDivisorForSum K S b s hs).toCycle (S.toScheme.fromSpecStalk x p) *
          (primeQuotientElementOrder p f - primeQuotientElementOrder p g) := by
  let R := S.toScheme.presheaf.stalk x
  let j : PrimeSpectrum R → S.toScheme := fun p => S.toScheme.fromSpecStalk x p
  letI := schemeLocalSpectrum_isPreimmersion x
  have hj : Function.Injective j := (IsPreimmersion.isEmbedding (S.toScheme.fromSpecStalk x)).injective
  let a := toricSectionLocalEquation K S.inclusion b s x
  have ha : a ≠ 0 := toricSectionLocalEquation_ne_zero K S.inclusion b s hs x
  let T := heightOnePrimesContaining a ha
  let m (y : S.toScheme) := (surfaceSectionDivisorForSum K S b s hs).toCycle y
  let L (y : ToricSurfaceSectionSupport K S b s hs) :=
    m y.val * AlgebraicCycle.map
      (toricSurfaceComponentInclusion K S (toricSurfaceSectionPoint K S b s hs y)) (fun _ => ()) (fun _ => ())
      (rationalFunctionCycle (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y)) x
  let F (p : PrimeSpectrum R) :=
    m (j p) * (primeQuotientElementOrder p f - primeQuotientElementOrder p g)
  have hCycle : toricSurfaceSectionPrincipalIntersection K S v b s hs hAvoid x =
      ∑ y : ToricSurfaceSectionSupport K S b s hs, L y := by
    simp only [toricSurfaceSectionPrincipalIntersection,Function.locallyFinsuppWithin.coe_sum,
      Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul,L,m]
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hCycle]
  apply finiteSupport_sum_eq_local_sum j hj T m L F
  · intro p hp h
    obtain ⟨hf',hg'⟩ := hAvoidLocal p hp
    change m (j p) * (primeQuotientElementOrder p f - primeQuotientElementOrder p g) =
      m (j p) * AlgebraicCycle.map
        (toricSurfaceComponentInclusion K S (toricSurfaceSectionPoint K S b s hs ⟨j p,h⟩))
        (fun _ => ()) (fun _ => ())
        (rationalFunctionCycle (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid ⟨j p,h⟩)) x
    rw [toricSurfaceSectionComponent_localTerm K S v b s hs hAvoid ⟨j p,h⟩ x hx p rfl f g hf hg hRatio hf' hg']
  · intro p hp h
    dsimp [F]
    rw [h,zero_mul]
  · intro y hy
    let q := toricSurfaceSectionPoint K S b s hs y
    let c := toricSurfaceComponentInclusion K S q
    by_cases hRange : x ∈ Set.range c
    · have hSpec : y.val ⤳ x := (toricSurfaceComponent_mem_range_iff K S q x).mp hRange
      have hY : y.val ∈ Set.range j := by
        change y.val ∈ Set.range (S.toScheme.fromSpecStalk x)
        rw [Scheme.range_fromSpecStalk]
        exact hSpec
      obtain ⟨p,hp⟩ := hY
      have hp1 : p.asIdeal.height = 1 := by
        rw [schemeLocalSpectrum_height]
        change coheight (j p) = 1
        rw [hp]
        exact q.property
      have hD : (surfaceSectionDivisorForSum K S b s hs).toCycle (j p) ≠ 0 := by
        rw [hp]
        exact y.property
      change (surfaceSectionDivisorForSum K S b s hs).toCycle (S.toScheme.fromSpecStalk x p) ≠ 0 at hD
      rw [toricSurfaceSection_cycle_generalization K S b s hs x p] at hD
      have hMem : a ∈ p.asIdeal :=
        (schemeLocalSpectrum_element_order_ne_zero_iff_mem x p hp1 a ha).mp hD
      have hpT : p ∈ T := (mem_heightOnePrimesContaining a ha p).mpr ⟨hp1,hMem⟩
      exact (hy ⟨p,hpT,hp⟩).elim
    · change m y.val * AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
        (rationalFunctionCycle (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y)) x = 0
      rw [closedImmersion_cycle_map_apply_outside c _ x hRange,mul_zero]

end

end Uniruledness.AbelianCover
