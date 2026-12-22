import Uniruledness.AbelianCover.RationalFunctionUnitLocus
import Uniruledness.AbelianCover.ClosedImmersionLocalSpectrum

/-!
# Local rational intersection in the actual scheme stalk of a surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical
open scoped BigOperators

noncomputable section

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (x : X)

theorem rationalFunctionUnitAt_primeLocalization (v : X.functionField)
    (p : PrimeSpectrum (X.presheaf.stalk x))
    (h : rationalFunctionUnitAt v (X.fromSpecStalk x p)) :
    ∃ u : (Localization.AtPrime p.asIdeal)ˣ,
      primeLocalizationToFractionField X.functionField p u = v := by
  obtain ⟨u,hu⟩ := h
  let e := schemeLocalSpectrum_stalkEquiv x p
  refine ⟨Units.map e.toMonoidHom u,?_⟩
  change primeLocalizationToFractionField X.functionField p (e (u : X.presheaf.stalk (X.fromSpecStalk x p))) = v
  exact (schemeLocalSpectrum_stalkEquiv_functionField x (show Spec (X.presheaf.stalk x) from p)
    (u : X.presheaf.stalk (X.fromSpecStalk x p))).trans hu

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a surface point where a regular divisor meets a rational
function properly, choose regular representatives of the rational
function that avoid the components of the divisor. The local
intersection formula uses actual scheme orders on both sets of
height-one primes. -/
theorem exists_schemeLocalRationalIntersection
    (s : X.presheaf.stalk x) (hs : s ≠ 0)
    (v : X.functionField) (hv : v ≠ 0)
    (hDim : ringKrullDim (X.presheaf.stalk x) ≤ (2 : WithBot ℕ∞))
    (hProper : ∀ p ∈ heightOnePrimesContaining s hs,
      rationalFunctionUnitAt v (X.fromSpecStalk x p)) :
    ∃ (f g : X.presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0),
      algebraMap (X.presheaf.stalk x) X.functionField f /
        algebraMap (X.presheaf.stalk x) X.functionField g = v ∧
      (∀ p ∈ heightOnePrimesContaining s hs, f ∉ p.asIdeal ∧ g ∉ p.asIdeal) ∧
      (∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
        Scheme.ord v (X.fromSpecStalk x p) * primeQuotientElementOrder p s) =
      ∑ p ∈ heightOnePrimesContaining s hs,
        Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField s) (X.fromSpecStalk x p) *
          (primeQuotientElementOrder p f - primeQuotientElementOrder p g) := by
  classical
  let R := X.presheaf.stalk x
  obtain ⟨f,g,hf,hg,hRatio,hAvoid⟩ := fraction_eq_div_avoiding_primes X.functionField v hv
    (heightOnePrimesContaining s hs) (fun p hp => rationalFunctionUnitAt_primeLocalization x v p (hProper p hp))
  refine ⟨f,g,hf,hg,hRatio,hAvoid,?_⟩
  calc
    _ = ∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
        (heightOneLocalElementOrder p f - heightOneLocalElementOrder p g) * primeQuotientElementOrder p s := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp1 : p.asIdeal.height = 1 := by
        rcases Finset.mem_union.mp hp with h | h
        · exact ((mem_heightOnePrimesContaining f hf p).mp h).1
        · exact ((mem_heightOnePrimesContaining g hg p).mp h).1
      rw [← hRatio,schemeLocalSpectrum_fraction_order x p hp1 f g hf hg]
    _ = ∑ p ∈ heightOnePrimesContaining s hs,
          heightOneLocalElementOrder p s * (primeQuotientElementOrder p f - primeQuotientElementOrder p g) :=
      localRationalIntersection_comm_of_proper s f g hs hf hg hDim hAvoid
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp1 := ((mem_heightOnePrimesContaining s hs p).mp hp).1
      rw [schemeLocalSpectrum_element_order x p hp1 s hs]

/-- A rational function whose regular numerator and denominator both
avoid a local height-one prime has zero actual order there. -/
theorem schemeLocalSpectrum_fraction_order_eq_zero_of_notMem
    (p : PrimeSpectrum (X.presheaf.stalk x)) (hp : p.asIdeal.height = 1)
    (a b : X.presheaf.stalk x) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a ∉ p.asIdeal) (hb' : b ∉ p.asIdeal) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a /
      algebraMap (X.presheaf.stalk x) X.functionField b) (X.fromSpecStalk x p) = 0 := by
  rw [schemeLocalSpectrum_fraction_order x p hp a b ha hb,
    heightOneLocalElementOrder_eq_zero_of_notMem p a ha',
    heightOneLocalElementOrder_eq_zero_of_notMem p b hb',sub_zero]

end

end Uniruledness.AbelianCover
