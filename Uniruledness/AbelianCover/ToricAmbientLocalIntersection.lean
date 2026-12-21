import Uniruledness.AbelianCover.ToricAmbientSectionIntersectionData

/-!
# Local reciprocity at every codimension-two point of the actual toric threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance ambientLocalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance ambientLocalProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance ambientLocalNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

variable (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback (𝟙 (toricScheme K)) b.toModule s ≠ 0)
    (v : (toricScheme K).functionField)

private abbrev ambientD := toricPulledBackSectionCartier K (𝟙 (toricScheme K)) b s hs
private abbrev ambientA (x : toricScheme K) := toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAmbientSection_cycle_generalization
    (x : toricScheme K) (p : PrimeSpectrum ((toricScheme K).presheaf.stalk x)) :
    (ambientD K b s hs).toCycle ((toricScheme K).fromSpecStalk x p) =
      Scheme.ord (algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField
        (ambientA K b s x)) ((toricScheme K).fromSpecStalk x p) := by
  let i := toricPulledBackPointChart K (𝟙 (toricScheme K)) x
  have hy : (toricScheme K).fromSpecStalk x p ∈
      toricNonemptyPullbackOpen K (𝟙 (toricScheme K)) i :=
    (schemeLocalSpectrum_specializes x p).mem_open
      (toricNonemptyPullbackOpen K (𝟙 (toricScheme K)) i).isOpen
      (toricPulledBackPointChart_mem K (𝟙 (toricScheme K)) x)
  have hEq := toricSectionLocalEquation_functionField K (𝟙 (toricScheme K)) b s hs x
  change algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField
    (ambientA K b s x) = ((ambientD K b s hs).equation i : (toricScheme K).functionField) at hEq
  rw [hEq]
  exact RationalCartierEquations.toCycle_apply _ (i := i) hy

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
include hs in
theorem toricAmbientSection_localProper
    (hAvoid : ∀ y : toricScheme K, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s y)
    (x : toricScheme K) (p : PrimeSpectrum ((toricScheme K).presheaf.stalk x))
    (hp : p.asIdeal.height = 1) (hMem : ambientA K b s x ∈ p.asIdeal) :
    rationalFunctionUnitAt v ((toricScheme K).fromSpecStalk x p) := by
  let y := (toricScheme K).fromSpecStalk x p
  have hY : coheight y = 1 := (schemeLocalSpectrum_height x p).symm.trans hp
  have ha := toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x
  have hNonzero := (schemeLocalSpectrum_element_order_ne_zero_iff_mem x p hp _ ha).mpr hMem
  have hD : (ambientD K b s hs).toCycle y ≠ 0 := by
    rw [toricAmbientSection_cycle_generalization K b s hs x p]
    exact hNonzero
  by_contra hBad
  exact hD (toricPulledBackSectionCartier_zero_of_nonvanishing K (𝟙 (toricScheme K)) b s hs y
    (hAvoid y hY hBad))

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local intersection identity on the threefold holds in the
two-dimensional local ring at any codimension-two point. -/
theorem exists_toricAmbientSection_localIntersection
    (hv : v ≠ 0)
    (hAvoid : ∀ y : toricScheme K, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s y)
    (x : toricScheme K) (hx : coheight x = 2) :
    ∃ (f g : (toricScheme K).presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0),
      algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField f /
        algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField g = v ∧
      (∀ p ∈ heightOnePrimesContaining (ambientA K b s x)
        (toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x), f ∉ p.asIdeal ∧ g ∉ p.asIdeal) ∧
      (∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
        Scheme.ord v ((toricScheme K).fromSpecStalk x p) * primeQuotientElementOrder p (ambientA K b s x)) =
      ∑ p ∈ heightOnePrimesContaining (ambientA K b s x)
        (toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x),
        (ambientD K b s hs).toCycle ((toricScheme K).fromSpecStalk x p) *
          (primeQuotientElementOrder p f - primeQuotientElementOrder p g) := by
  let R := (toricScheme K).presheaf.stalk x
  have ha : ambientA K b s x ≠ 0 := toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x
  have hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞) :=
    Ring.krullDimLE_iff.mp (krullDimLE_of_coheight_le hx.le)
  obtain ⟨f,g,hf,hg,hRatio,hPrimes,hSum⟩ := exists_schemeLocalRationalIntersection x
    (ambientA K b s x) ha v hv hDim (fun p hp => by
      obtain ⟨hp1,hpMem⟩ := (mem_heightOnePrimesContaining (ambientA K b s x) ha p).mp hp
      exact toricAmbientSection_localProper K b s hs v hAvoid x p hp1 hpMem)
  refine ⟨f,g,hf,hg,hRatio,hPrimes,hSum.trans ?_⟩
  apply Finset.sum_congr rfl
  intro p hp
  rw [toricAmbientSection_cycle_generalization K b s hs x p]

end

end Uniruledness.AbelianCover
