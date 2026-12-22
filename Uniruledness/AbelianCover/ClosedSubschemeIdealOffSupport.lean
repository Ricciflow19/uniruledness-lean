import Uniruledness.AbelianCover.ClosedSubschemeIdealOpenRestriction
import Uniruledness.AbelianCover.ClosedSubschemeUnitIdeal
import Uniruledness.AppendixA.PullbackFactorizations
import Uniruledness.AppendixA.PullbackFrames

/-!
# Pullback of an ideal module outside its support
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA

universe u

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If a morphism misses the closed subscheme defined by an ideal,
its pullback of the ideal module is the unit module. -/
noncomputable def pullbackClosedSubschemeIdealIsoUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (h : I.comap f = ⊤) :
    (Scheme.Modules.pullback f).obj (closedSubschemeIdealModule I) ≅ structureModule X := by
  let U : Y.Opens := ⟨(I.support : Set Y)ᶜ, I.support.isClosed.isOpen_compl⟩
  have hSupport : (I.comap f).support = ⊥ := (Scheme.IdealSheafData.support_eq_bot_iff _).mpr h
  have hf : Set.range f ⊆ Set.range U.ι := by
    rw [← Scheme.Hom.coe_opensRange U.ι, U.opensRange_ι]
    rintro _ ⟨x, rfl⟩ hx
    have hx' : x ∈ (I.comap f).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hx
    rw [hSupport] at hx'
    exact hx'
  let g := IsOpenImmersion.lift U.ι f hf
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f hf
  have hU : I.comap U.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    apply Closeds.ext
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    simp only [Closeds.coe_preimage, Set.mem_preimage, Closeds.coe_bot, Set.mem_empty_iff_false,
      iff_false]
    exact x.property
  let M := closedSubschemeIdealModule I
  letI := closedSubschemeUnitIdeal_isIso U.toScheme
  let e : closedSubschemeIdealModule (I.comap U.ι) ≅ structureModule U.toScheme :=
    eqToIso (congrArg closedSubschemeIdealModule hU) ≪≫ asIso (kernel.ι (pushforwardUnitMap
      (⊤ : U.toScheme.IdealSheafData).subschemeι))
  let E := ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫
    closedSubschemeIdealModuleRestrictIso U.ι I ≪≫ e
  exact pullbackFactorization g U.ι f hg M ≪≫ (Scheme.Modules.pullback g).mapIso E ≪≫
    pullbackStructureModuleIso g

end Uniruledness.AbelianCover
