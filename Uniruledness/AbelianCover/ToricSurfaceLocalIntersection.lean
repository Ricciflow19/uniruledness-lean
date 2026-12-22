import Uniruledness.AbelianCover.ToricSurfaceSectionAvoidance
import Uniruledness.AbelianCover.ToricSectionLocalEquation
import Uniruledness.AbelianCover.SchemeLocalRationalIntersection

/-!
# Proper local intersections with a common toric section on a surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))

local instance surfaceIntersectionIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceIntersectionNoetherian : IsNoetherian S.toScheme := S.noetherian

variable (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0)
    (v : S.toScheme.functionField)

private abbrev D := toricPulledBackSectionCartier K S.inclusion b s hs
private abbrev a (x : S.toScheme) := toricSectionLocalEquation K S.inclusion b s x

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
include hs in
/-- If a common toric section avoids the nonunit locus of the rational
function at codimension one, the rational function is a unit at
every local component of the section divisor. -/
theorem toricSurfaceSection_localProper
    (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))
    (x : S.toScheme) (p : PrimeSpectrum (S.toScheme.presheaf.stalk x))
    (hp : p.asIdeal.height = 1) (hMem : a K S b s x ∈ p.asIdeal) :
    rationalFunctionUnitAt v (S.toScheme.fromSpecStalk x p) := by
  let y := S.toScheme.fromSpecStalk x p
  let i := toricPulledBackPointChart K S.inclusion x
  have hY : coheight y = 1 := (schemeLocalSpectrum_height x p).symm.trans hp
  have hy : y ∈ toricNonemptyPullbackOpen K S.inclusion i :=
    (schemeLocalSpectrum_specializes x p).mem_open (toricNonemptyPullbackOpen K S.inclusion i).isOpen
      (toricPulledBackPointChart_mem K S.inclusion x)
  have ha := toricSectionLocalEquation_ne_zero K S.inclusion b s hs x
  have hNonzero : Scheme.ord
      (algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField (a K S b s x)) y ≠ 0 :=
    (schemeLocalSpectrum_element_order_ne_zero_iff_mem x p hp _ ha).mpr hMem
  have hEq := toricSectionLocalEquation_functionField K S.inclusion b s hs x
  change algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField (a K S b s x) =
      ((D K S b s hs).equation i : S.toScheme.functionField) at hEq
  rw [hEq] at hNonzero
  have hD : (D K S b s hs).toCycle y ≠ 0 := by
    rw [RationalCartierEquations.toCycle_apply _ (i := i) hy]
    exact hNonzero
  by_contra hBad
  exact hD (toricPulledBackSectionCartier_zero_of_nonvanishing K S.inclusion b s hs y
    (hAvoid y hY hBad))

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local intersection formula on an actual integral surface uses
the cycle coefficient of the common section at the height-one primes. -/
theorem exists_toricSurfaceSection_localIntersection
    (hv : v ≠ 0)
    (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))
    (x : S.toScheme) :
    ∃ (f g : S.toScheme.presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0),
      algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField f /
        algebraMap (S.toScheme.presheaf.stalk x) S.toScheme.functionField g = v ∧
      (∀ p ∈ heightOnePrimesContaining (a K S b s x)
        (toricSectionLocalEquation_ne_zero K S.inclusion b s hs x), f ∉ p.asIdeal ∧ g ∉ p.asIdeal) ∧
      (∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
        Scheme.ord v (S.toScheme.fromSpecStalk x p) * primeQuotientElementOrder p (a K S b s x)) =
      ∑ p ∈ heightOnePrimesContaining (a K S b s x)
        (toricSectionLocalEquation_ne_zero K S.inclusion b s hs x),
        (D K S b s hs).toCycle (S.toScheme.fromSpecStalk x p) *
          (primeQuotientElementOrder p f - primeQuotientElementOrder p g) := by
  let R := S.toScheme.presheaf.stalk x
  have ha : a K S b s x ≠ 0 := toricSectionLocalEquation_ne_zero K S.inclusion b s hs x
  have hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞) :=
    Ring.krullDimLE_iff.mp (krullDimLE_of_coheight_le (S.coheight_le_two K x))
  obtain ⟨f,g,hf,hg,hRatio,hPrimes,hSum⟩ := exists_schemeLocalRationalIntersection x
    (a K S b s x) ha v hv hDim (fun p hp => by
      obtain ⟨hp1,hpMem⟩ := (mem_heightOnePrimesContaining (a K S b s x) ha p).mp hp
      exact toricSurfaceSection_localProper K S b s hs v hAvoid x p hp1 hpMem)
  refine ⟨f,g,hf,hg,hRatio,hPrimes,hSum.trans ?_⟩
  apply Finset.sum_congr rfl
  intro p hp
  let y := S.toScheme.fromSpecStalk x p
  let i := toricPulledBackPointChart K S.inclusion x
  have hy : y ∈ toricNonemptyPullbackOpen K S.inclusion i :=
    (schemeLocalSpectrum_specializes x p).mem_open (toricNonemptyPullbackOpen K S.inclusion i).isOpen
      (toricPulledBackPointChart_mem K S.inclusion x)
  have hEq := toricSectionLocalEquation_functionField K S.inclusion b s hs x
  change algebraMap R S.toScheme.functionField (a K S b s x) =
      ((D K S b s hs).equation i : S.toScheme.functionField) at hEq
  rw [hEq,RationalCartierEquations.toCycle_apply _ (i := i) hy]

end

end Uniruledness.AbelianCover
