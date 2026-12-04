import Uniruledness.AppendixA.AffineSheafLocalization
import Uniruledness.AppendixA.ToricFrameIsomorphisms

/-!
# From local rank-one frames to the toric atlas

Over a field, local triviality of a quasi-coherent rank-one module
supplies a frame on each of the maximal toric charts.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

/-- Local triviality of a module of rank one. -/
def HasLocalFrames {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ structureModule U.toScheme)

set_option backward.isDefEq.respectTransparency false in
theorem HasLocalFrames.restrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M : Y.Modules} (h : HasLocalFrames M) : HasLocalFrames (M.restrict f) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := h (f x)
  let V := f ⁻¹ᵁ U
  refine ⟨V, hx, ?_⟩
  have hV : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by
    rw [← Scheme.Hom.coe_opensRange U.ι, U.opensRange_ι]
    rintro _ ⟨y, rfl⟩
    exact y.property
  let g := IsOpenImmersion.lift U.ι (V.ι ≫ f) hV
  have hg : g ≫ U.ι = V.ι ≫ f := IsOpenImmersion.lift_fac U.ι (V.ι ≫ f) hV
  let _ : IsOpenImmersion (g ≫ U.ι) := hg.symm ▸ inferInstance
  let _ : IsOpenImmersion g := IsOpenImmersion.of_comp g U.ι
  exact ⟨(restrictionFactorization V.ι f (V.ι ≫ f) rfl M).symm ≪≫
    restrictionFactorization g U.ι (V.ι ≫ f) hg M ≪≫ restrictFrame g e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every quasi-coherent rank-one locally trivial module is trivial on the maximal toric charts. -/
noncomputable def maximalChartFramesOfLocalFrames (K : Type u) [Field K]
    (M : (toricScheme K).Modules) [M.IsQuasicoherent] (h : HasLocalFrames M) :
    MaximalChartFrames K M := by
  intro i
  let A := CommRingCat.of (ChartRing K (chartFacets i))
  let f : Spec A ⟶ toricScheme K := maximalChartInclusion K i
  letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  let N : (Spec A).Modules := M.restrict f
  letI : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  letI := affineSections_invertible_of_localFrames A N (h.restrict f)
  exact maximalChartInvertibleSheafIso K i N

/-- Assign the three Cartier coordinates to a rank-one locally trivial module. -/
noncomputable def lineBundleCoordinates (K : Type u) [Field K] (M : (toricScheme K).Modules)
    [M.IsQuasicoherent] (h : HasLocalFrames M) : Ray :=
  (maximalChartFramesCocycle K (maximalChartFramesOfLocalFrames K M h)).coordinates

theorem lineBundleCoordinates_of_iso (K : Type u) [Field K] {M N : (toricScheme K).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (hM : HasLocalFrames M) (hN : HasLocalFrames N)
    (e : M ≅ N) : lineBundleCoordinates K M hM = lineBundleCoordinates K N hN :=
  maximalChartFramesCocycle_coordinates_of_iso K e (maximalChartFramesOfLocalFrames K M hM)
    (maximalChartFramesOfLocalFrames K N hN)

end Uniruledness.AppendixA
