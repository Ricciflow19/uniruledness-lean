import Uniruledness.AbelianCover.ClosedSubschemeIdealOpenRestriction
import Uniruledness.AbelianCover.NormalizationBoundaryIdealFrames
import Uniruledness.AppendixA.ToricLineBundles

/-!
# Local triviality of the pulled-back boundary ideal module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Chart immersions with local frames at every point give local frames
on open subschemes. -/
theorem hasLocalFrames_of_chartImmersions {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (hf : IsOpenImmersion f),
      letI := hf
      x ∈ Set.range f ∧ Nonempty (M.restrict f ≅ structureModule Y)) :
    HasLocalFrames M := by
  intro x
  obtain ⟨Y, f, hf, hx, ⟨e⟩⟩ := h x
  letI : IsOpenImmersion f := hf
  let U := f.opensRange
  have hU : Set.range U.ι ⊆ Set.range f := by
    rw [← Scheme.Hom.coe_opensRange U.ι, U.opensRange_ι, Scheme.Hom.coe_opensRange]
  let g := IsOpenImmersion.lift f U.ι hU
  have hg : g ≫ f = U.ι := IsOpenImmersion.lift_fac f U.ι hU
  letI : IsOpenImmersion (g ≫ f) := hg.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
  letI : IsOpenImmersion g := IsOpenImmersion.of_comp g f
  refine ⟨U, ?_, ⟨restrictionFactorization g f U.ι hg M ≪≫ restrictFrame g e⟩⟩
  exact hx

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance boundaryLocallyPrincipalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic inverse image of a toric ray boundary has a
locally free defining ideal of rank one on the actual normalization. -/
theorem hBranchNormalization_boundaryIdeal_hasLocalFrames (a : Fin 6)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let p := toricKummerCoverMap K (hBranchRatio K)
    HasLocalFrames (closedSubschemeIdealModule ((rayBoundaryIdeal K a).comap p)) := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  let I := (rayBoundaryIdeal K a).comap p
  change HasLocalFrames (closedSubschemeIdealModule I)
  apply hasLocalFrames_of_chartImmersions
  intro z
  obtain ⟨i, y, hy⟩ := maximalCharts_jointlySurjective K (p z)
  let f := maximalChartInclusion K i
  letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  obtain ⟨v, hv, hRange, ⟨e⟩⟩ := hBranchNormalization_boundaryIdealFrame K i a hζ
  letI : IsOpenImmersion v := hv
  refine ⟨_, v, hv, ?_, ⟨closedSubschemeIdealModuleRestrictIso v I ≪≫ e.symm⟩⟩
  rw [hRange]
  change p z ∈ f.opensRange
  exact ⟨y, hy⟩

end

end Uniruledness.AbelianCover
