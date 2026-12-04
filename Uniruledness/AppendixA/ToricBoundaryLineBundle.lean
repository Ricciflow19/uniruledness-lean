import Uniruledness.AppendixA.ToricDescendedLineBundles
import Uniruledness.AppendixA.ToricGeometricGeneration
import Uniruledness.AppendixA.AdmissibilityBridges

/-!
# The boundary line bundle H

The invariant divisor of ray 5 defines the line bundle H. Its section with
constant Laurent expansion trivializes every maximal chart meeting the
boundary of ray 0.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u
variable (K : Type u) [Field K]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

/-- The line bundle of the invariant boundary divisor indexed by ray 5. -/
noncomputable def hLineBundle : (toricScheme K).Modules :=
  cocycleGluedModule K (divisorUnitCocycle K (boundaryDivisor 5))

instance hLineBundle_isQuasicoherent : (hLineBundle K).IsQuasicoherent :=
  inferInstanceAs ((cocycleGluedModule K _).IsQuasicoherent)

theorem hLineBundle_hasLocalFrames : HasLocalFrames (hLineBundle K) :=
  cocycleGluedModule_hasLocalFrames K _

theorem hLineBundle_coordinates :
    lineBundleCoordinates K (hLineBundle K) (hLineBundle_hasLocalFrames K) = boundaryClass 5 :=
  (cocycleGluedModule_lineBundleCoordinates K _).trans (ToricUnitCocycle.coordinates_divisor _)

theorem hLineBundle_hasGlobalSectionFrames : HasGlobalSectionFrames K (hLineBundle K) := by
  apply (hasGlobalSectionFrames_iff_nonnegative K (hLineBundle K) (hLineBundle_hasLocalFrames K)).mpr
  rw [hLineBundle_coordinates]
  decide

private theorem exists_hToricSection :
    ∃ σ : ToricSection K (boundaryDivisor 5),
      ∀ i, 0 ∈ chartFacets i → σ.onChart i = 1 := by
  let d := boundaryDivisor 5
  let f : TorusRing K := AddMonoidAlgebra.single 0 1
  have hf : f ∈ Set.range (ToricSection.toTorus (R := K) (d := d)) := by
    apply (ToricSection.mem_range_toTorus_iff (d := d) f).mpr
    intro m hm a
    have hzero : m = 0 := by simpa [f, AddMonoidAlgebra.coeff_single] using hm
    subst m
    simp only [map_zero, zero_add, d, boundaryDivisor]
    split <;> decide
  obtain ⟨σ, hσ⟩ := hf
  refine ⟨σ, fun i hi => (sectionOnTorus_injective K d i (chartFacets i)) ?_⟩
  rw [σ.toTorus_onChart, hσ]
  change f = sectionOnTorus K d i (chartFacets i) 1
  rw [AddMonoidAlgebra.one_def, sectionOnTorus_single]
  change AddMonoidAlgebra.single (0 : Character) (1 : K) =
    AddMonoidAlgebra.single (0 - divisorLocalCharacter d i) (1 : K)
  rw [hCharacter_eq_zero_on_boundaryZeroChart i hi, sub_zero]

private theorem castCocycleSection_onChart {c d : ToricUnitCocycle K} (h : c = d) (σ : c.Section)
    (i : MaximalChart) : (cast (congrArg ToricUnitCocycle.Section h) σ).onChart i = σ.onChart i := by
  subst d
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- One global section of H trivializes every maximal chart meeting the boundary of ray 0. -/
theorem hLineBundle_exists_boundaryZeroSection :
    ∃ x : Γ(hLineBundle K, ⊤), ∀ i, 0 ∈ chartFacets i →
      IsIso ((Scheme.Modules.restrictFunctor (maximalChartInclusion K i)).map (globalSectionHom _ x)) := by
  let d := boundaryDivisor 5
  let c := divisorUnitCocycle K d
  let frames := cocycleGluedModuleChartFrames K c
  let c' := maximalChartFramesCocycle K frames
  let E := globalSectionsEquivCocycle K frames
  obtain ⟨σ, hσ⟩ := exists_hToricSection K
  let τ := (ToricUnitCocycle.divisorSectionEquiv (R := K) d).symm σ
  let he : c = c' := (cocycleGluedModuleChartFrames_cocycle K c).symm
  let τ' : c'.Section := cast (congrArg ToricUnitCocycle.Section he) τ
  let x := E.symm τ'
  refine ⟨x, fun i hi => (chartSectionHom_isIso_iff_isUnit K frames x i).mpr ?_⟩
  have hv : maximalChartSectionCoordinate K frames x i = τ'.onChart i :=
    congrArg (fun z : c'.Section => z.onChart i) (E.apply_symm_apply τ')
  have ht : τ'.onChart i = 1 :=
    (castCocycleSection_onChart K he τ i).trans (hσ i hi)
  rw [hv, ht]
  exact isUnit_one

end Uniruledness.AppendixA
