import Uniruledness.AbelianCover.ToricSurfaceIntersectionCycles

/-!
# Identify the global component cycle coefficients with the local
prime-quotient orders at closed points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K)

local instance surfaceLocalTermIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceLocalTermNoetherian : IsNoetherian S.toScheme := S.noetherian

variable (v : S.toScheme.functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0)
    (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))

private abbrev D := toricPulledBackSectionCartier K S.inclusion b s hs

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section cycle at a generalization is computed by its
regular equation in the local ring of the centre point. -/
theorem toricSurfaceSection_cycle_generalization
    (x : S.toScheme) (p : PrimeSpectrum (S.toScheme.presheaf.stalk x)) :
    (D K S b s hs).toCycle (S.toScheme.fromSpecStalk x p) =
      Scheme.ord (algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField
        (toricSectionLocalEquation K S.inclusion b s x)) (S.toScheme.fromSpecStalk x p) := by
  let y := S.toScheme.fromSpecStalk x p
  let i := toricPulledBackPointChart K S.inclusion x
  have hy : y ∈ toricNonemptyPullbackOpen K S.inclusion i :=
    (schemeLocalSpectrum_specializes x p).mem_open (toricNonemptyPullbackOpen K S.inclusion i).isOpen
      (toricPulledBackPointChart_mem K S.inclusion x)
  have hEq := toricSectionLocalEquation_functionField K S.inclusion b s hs x
  rw [hEq]
  exact RationalCartierEquations.toCycle_apply _ (i := i) hy

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pushed-forward common section cycle of a principal-divisor
component has at a closed point the local prime-quotient coefficient
appearing in local intersection reciprocity. -/
theorem toricSurfacePrincipalComponent_localTerm
    (y : ToricSurfacePrincipalSupport K S v) (x : S.toScheme)
    (hx : IsClosed ({x} : Set S.toScheme))
    (p : PrimeSpectrum (S.toScheme.presheaf.stalk x))
    (hp : S.toScheme.fromSpecStalk x p = y.val) :
    AlgebraicCycle.map
      (toricSurfaceComponentInclusion K S (toricSurfacePrincipalPoint K S v y)) (fun _ => ()) (fun _ => ())
      (toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid y) x =
      primeQuotientElementOrder p (toricSectionLocalEquation K S.inclusion b s x) := by
  let q := toricSurfacePrincipalPoint K S v y
  let C := toricSurfaceComponentScheme K S q
  let c := toricSurfaceComponentInclusion K S q
  have hSpec : y.val ⤳ x := hp ▸ schemeLocalSpectrum_specializes x p
  have hRange : x ∈ Set.range c := (toricSurfaceComponent_mem_range_iff K S q x).mpr hSpec
  obtain ⟨z,hz⟩ := hRange
  subst x
  have hPre : c ⁻¹' {c z} = ({z} : Set C) := by
    ext t
    exact c.isClosedEmbedding.injective.eq_iff
  have hzClosed : IsClosed ({z} : Set C) := hPre ▸ hx.preimage c.continuous
  have hzOne := toricSurfaceComponent_closed_coheight_one K S q z hzClosed
  have hpEq : p = closedImmersionStalkPrime c z :=
    closedImmersionStalkPrime_eq_of_genericImage c z p
      (hp.trans (toricSurfaceComponentInclusion_generic K S q).symm)
  rw [hpEq]
  change AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
    (toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid y) (c z) = _
  rw [closedImmersion_cycle_map_apply_image c (residueDegree_one_closedImmersion c)]
  exact toricSectionLocalEquation_closedCurve_order K S.inclusion b s c
    (toricSurfacePrincipalComponent_section_ne_zero K S v b s hAvoid y) z hzOne

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pushed-forward principal cycle of the restricted rational
function on a section component gives the difference of its local
prime-quotient orders at a closed point. -/
theorem toricSurfaceSectionComponent_localTerm
    (y : ToricSurfaceSectionSupport K S b s hs) (x : S.toScheme)
    (hx : IsClosed ({x} : Set S.toScheme))
    (p : PrimeSpectrum (S.toScheme.presheaf.stalk x))
    (hp : S.toScheme.fromSpecStalk x p = y.val)
    (f g : S.toScheme.presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0)
    (hRatio : algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField f /
      algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField g = v)
    (hf' : f ∉ p.asIdeal) (hg' : g ∉ p.asIdeal) :
    AlgebraicCycle.map
      (toricSurfaceComponentInclusion K S (toricSurfaceSectionPoint K S b s hs y)) (fun _ => ()) (fun _ => ())
      (rationalFunctionCycle (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y)) x =
      primeQuotientElementOrder p f - primeQuotientElementOrder p g := by
  let q := toricSurfaceSectionPoint K S b s hs y
  let C := toricSurfaceComponentScheme K S q
  let c := toricSurfaceComponentInclusion K S q
  have hSpec : y.val ⤳ x := hp ▸ schemeLocalSpectrum_specializes x p
  have hRange : x ∈ Set.range c := (toricSurfaceComponent_mem_range_iff K S q x).mpr hSpec
  obtain ⟨z,hz⟩ := hRange
  subst x
  have hPre : c ⁻¹' {c z} = ({z} : Set C) := by
    ext t
    exact c.isClosedEmbedding.injective.eq_iff
  have hzClosed : IsClosed ({z} : Set C) := hPre ▸ hx.preimage c.continuous
  have hzOne := toricSurfaceComponent_closed_coheight_one K S q z hzClosed
  have hpEq : p = closedImmersionStalkPrime c z :=
    closedImmersionStalkPrime_eq_of_genericImage c z p
      (hp.trans (toricSurfaceComponentInclusion_generic K S q).symm)
  rw [hpEq] at hf' hg' ⊢
  change AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
    (rationalFunctionCycle (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y)) (c z) = _
  rw [closedImmersion_cycle_map_apply_image c (residueDegree_one_closedImmersion c)]
  change Scheme.ord (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y) z = _
  exact rationalFunctionClosedRestriction_order c v
    (by rw [toricSurfaceComponentInclusion_generic]; exact toricSurfaceSectionSupport_unit K S v b s hs hAvoid y)
    z hzOne f g hf hg hRatio hf' hg'

end

end Uniruledness.AbelianCover
