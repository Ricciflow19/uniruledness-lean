import Uniruledness.AbelianCover.AffineLineFrameSectionCoefficients
import Uniruledness.AbelianCover.ToricNefPullbackCartier
import Uniruledness.AppendixA.ToricSectionGluing

/-!
# Geometric global sections with prescribed monomial chart coefficients
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]
    (d : InvariantDivisor) (w : Character)
    (hw : ∀ a : Fin 6, 0 ≤ d a + rayPairing a w)

/-- The regular character in each chart of a feasible Laurent monomial. -/
def toricMonomialChartCharacter (i : MaximalChart) : characterMonoid (chartFacets i) :=
  ⟨w + divisorLocalCharacter d i,by
    intro a ha
    rw [map_add,divisorLocalCharacter_pairing d i ha,add_comm]
    exact hw a⟩

theorem toricMonomialChartCharacter_weight (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    rayPairing a (toricMonomialChartCharacter d w hw i) = d a + rayPairing a w := by
  change rayPairing a (w + divisorLocalCharacter d i) = _
  rw [map_add,divisorLocalCharacter_pairing d i ha,add_comm]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each feasible Laurent monomial gives a genuine global section
of the cocycle line bundle with exactly the prescribed chart monomials. -/
theorem exists_toricMonomialGlobalSection :
    ∃ s : Γ(cocycleGluedModule K (divisorUnitCocycle K d),⊤),
      ∀ i : MaximalChart,
        maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s i =
          AddMonoidAlgebra.single (toricMonomialChartCharacter d w hw i) (1 : K) := by
  let c := divisorUnitCocycle K d
  let frames := cocycleGluedModuleChartFrames K c
  let c' := maximalChartFramesCocycle K frames
  let E := globalSectionsEquivCocycle K frames
  have hRange : AddMonoidAlgebra.single w (1 : K) ∈ Set.range (ToricSection.toTorus (R := K) (d := d)) := by
    apply (ToricSection.mem_range_toTorus_iff (d := d) _).mpr
    intro m hm a
    have he : m = w := by simpa [AddMonoidAlgebra.coeff_single] using hm
    subst m
    simpa only [add_comm] using hw a
  obtain ⟨σ,hσ⟩ := hRange
  have hChart (i : MaximalChart) : σ.onChart i =
      AddMonoidAlgebra.single (toricMonomialChartCharacter d w hw i) (1 : K) := by
    apply sectionOnTorus_injective K d i (chartFacets i)
    rw [σ.toTorus_onChart,hσ,sectionOnTorus_single]
    congr 1
    change w = w + divisorLocalCharacter d i - divisorLocalCharacter d i
    abel
  let τ := (ToricUnitCocycle.divisorSectionEquiv (R := K) d).symm σ
  let he : c = c' := (cocycleGluedModuleChartFrames_cocycle K c).symm
  let τ' : c'.Section := cast (congrArg ToricUnitCocycle.Section he) τ
  let s := E.symm τ'
  refine ⟨s,fun i => ?_⟩
  have hCoord : maximalChartSectionCoordinate K frames s i = τ'.onChart i :=
    congrArg (fun z : c'.Section => z.onChart i) (E.apply_symm_apply τ')
  have hCast {α β : ToricUnitCocycle K} (h : α = β) (z : α.Section) :
      (cast (congrArg ToricUnitCocycle.Section h) z).onChart i = z.onChart i := by
    subst β
    rfl
  exact hCoord.trans ((hCast he τ).trans (hChart i))

end

end Uniruledness.AbelianCover
