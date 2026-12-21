import Uniruledness.AbelianCover.ToricPulledBackSectionCartier
import Uniruledness.AbelianCover.ClosedImmersionLocalSpectrum
import Uniruledness.AbelianCover.SchemeOrderUnitCriterion

/-!
# The local equation of a common toric section and its curve restrictions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {Y : Scheme.{u}} [IsIntegral Y]
    (g : Y ⟶ toricScheme K) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))

/-- A regular local equation of the pulled-back common section,
chosen using the maximal chart of the image point. -/
def toricSectionLocalEquation (x : Y) : Y.presheaf.stalk x :=
  let i := toricPulledBackPointChart K g x
  Y.presheaf.germ (toricNonemptyPullbackOpen K g i) x (toricPulledBackPointChart_mem K g x)
    (g.app (toricMaximalChartOpen K i.val)
      (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i.val) s))

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- This regular equation represents the corresponding actual
Cartier equation in the generic function field. -/
theorem toricSectionLocalEquation_functionField
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) (x : Y) :
    algebraMap (Y.presheaf.stalk x) Y.functionField (toricSectionLocalEquation K g b s x) =
      ((toricPulledBackSectionCartier K g b s hs).equation (toricPulledBackPointChart K g x) : Y.functionField) := by
  let i := toricPulledBackPointChart K g x
  letI : Nonempty (toricNonemptyPullbackOpen K g i) := i.property
  rw [toricPulledBackSectionCartier_equation]
  exact Y.algebraMap_germ_eq_germToFunctionField (toricPulledBackPointChart_mem K g x) _

theorem toricSectionLocalEquation_ne_zero
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) (x : Y) :
    toricSectionLocalEquation K g b s x ≠ 0 := by
  intro h
  have hEq := toricSectionLocalEquation_functionField K g b s hs x
  rw [h,map_zero] at hEq
  exact (toricPulledBackSectionCartier K g b s hs).equation _ |>.ne_zero hEq.symm

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular local equation is compatible with pullback to any
integral scheme mapping to the source. -/
theorem toricSectionLocalEquation_stalkMap {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Y) (z : C) :
    c.stalkMap z (toricSectionLocalEquation K g b s (c z)) =
      toricSectionLocalEquation K (c ≫ g) b s z := by
  let i := toricPointChartIndex K (g (c z))
  let U := toricMaximalChartOpen K i
  let a := lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i) s
  let V := g ⁻¹ᵁ U
  have hz : c z ∈ V := toricPointChartIndex_mem K (g (c z))
  have h := ConcreteCategory.congr_hom (c.germ_stalkMap V z hz) (g.app U a)
  change c.stalkMap z (Y.presheaf.germ V (c z) hz (g.app U a)) =
    C.presheaf.germ (c ⁻¹ᵁ V) z hz (c.app V (g.app U a)) at h
  change c.stalkMap z (Y.presheaf.germ V (c z) hz (g.app U a)) =
    C.presheaf.germ ((c ≫ g) ⁻¹ᵁ U) z hz ((c ≫ g).app U a)
  rw [Scheme.Hom.comp_app]
  exact h

variable [IsNoetherian Y]

/-- The coefficient of the actual Cartier cycle is the order of this
regular local equation on the source. -/
theorem toricSectionLocalEquation_cycle
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) (x : Y) :
    (toricPulledBackSectionCartier K g b s hs).toCycle x =
      Scheme.ord (algebraMap (Y.presheaf.stalk x) Y.functionField (toricSectionLocalEquation K g b s x)) x := by
  rw [toricSectionLocalEquation_functionField K g b s hs x]
  exact RationalCartierEquations.toCycle_apply _ (toricPulledBackPointChart_mem K g x)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a genuine closed integral curve, the Cartier-cycle coefficient
of the common section is the prime-quotient order of its equation in
the ambient local ring. -/
theorem toricSectionLocalEquation_closedCurve_order {C : Scheme.{u}}
    [IsIntegral C] [IsNoetherian C] (c : C ⟶ Y) [IsClosedImmersion c]
    (hs : schemeGlobalSectionPullback (c ≫ g) b.toModule s ≠ 0)
    (z : C) (hz : coheight z = 1) :
    (toricPulledBackSectionCartier K (c ≫ g) b s hs).toCycle z =
      primeQuotientElementOrder (closedImmersionStalkPrime c z) (toricSectionLocalEquation K g b s (c z)) := by
  have ha : toricSectionLocalEquation K g b s (c z) ∉ (closedImmersionStalkPrime c z).asIdeal := by
    intro h
    change c.stalkMap z (toricSectionLocalEquation K g b s (c z)) = 0 at h
    rw [toricSectionLocalEquation_stalkMap K g b s c z] at h
    exact toricSectionLocalEquation_ne_zero K (c ≫ g) b s hs z h
  rw [toricSectionLocalEquation_cycle K (c ≫ g) b s hs z,
    ← toricSectionLocalEquation_stalkMap K g b s c z,
    closedImmersionStalkQuotient_element_order c z hz _ ha]
  rfl

end

end Uniruledness.AbelianCover
