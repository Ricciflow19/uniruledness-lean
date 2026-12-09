import Uniruledness.AbelianCover.ExplicitBranchSections

/-!
# Global branch sections of the geometric line bundle
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

noncomputable def hBranchFrames : MaximalChartFrames K (hLineBundle K) :=
  cocycleGluedModuleChartFrames K (divisorUnitCocycle K (boundaryDivisor 5))

private theorem hBranchFrames_cocycle :
    divisorUnitCocycle K (boundaryDivisor 5) = maximalChartFramesCocycle K (hBranchFrames K) :=
  (cocycleGluedModuleChartFrames_cocycle K (divisorUnitCocycle K (boundaryDivisor 5))).symm

private noncomputable def hBranchCocycleSection (b : Fin 4) :
    (maximalChartFramesCocycle K (hBranchFrames K)).Section :=
  cast (congrArg ToricUnitCocycle.Section (hBranchFrames_cocycle K))
    ((ToricUnitCocycle.divisorSectionEquiv (R := K) (boundaryDivisor 5)).symm (hBranchSection K b))

/-- The four explicit sections of the geometric line bundle H. -/
noncomputable def hBranchGlobalSection (b : Fin 4) : Γ(hLineBundle K, ⊤) :=
  (globalSectionsEquivCocycle K (hBranchFrames K)).symm (hBranchCocycleSection K b)

private theorem castSection_onChart {c d : ToricUnitCocycle K} (h : c = d)
    (x : c.Section) (i : MaximalChart) :
    (cast (congrArg ToricUnitCocycle.Section h) x).onChart i = x.onChart i := by
  subst d
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The global sections have the required Laurent monomial coordinates in every frame. -/
theorem hBranchGlobalSection_coordinate (b : Fin 4) (i : MaximalChart) :
    maximalChartSectionCoordinate K (hBranchFrames K) (hBranchGlobalSection K b) i =
      hBranchOnChart K b i := by
  let E := globalSectionsEquivCocycle K (hBranchFrames K)
  let τ := hBranchCocycleSection K b
  have h := congrArg (fun z : (maximalChartFramesCocycle K (hBranchFrames K)).Section => z.onChart i)
    (E.apply_symm_apply τ)
  change maximalChartSectionCoordinate K (hBranchFrames K) (hBranchGlobalSection K b) i =
    τ.onChart i at h
  rw [h]
  exact castSection_onChart K (hBranchFrames_cocycle K)
    ((ToricUnitCocycle.divisorSectionEquiv (R := K) (boundaryDivisor 5)).symm (hBranchSection K b)) i

end Uniruledness.AbelianCover
