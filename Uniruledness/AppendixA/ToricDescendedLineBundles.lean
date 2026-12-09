import Uniruledness.AppendixA.ToricCocycleDescent
import Uniruledness.AppendixA.ToricGeometricSections

/-!
# Geometric realization of the Cartier classes

The module descended from a toric cocycle is a locally free, quasi-coherent
module of rank one. In particular the Cartier class `threeL` is realized
by a line bundle with only the zero global section.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u
variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

private noncomputable def maximalChartOpen (i : MaximalChart) : (toricScheme R).Opens :=
  (maximalChartInclusion R i).opensRange

set_option backward.isDefEq.respectTransparency false in
private noncomputable def chartFrameOnOpen {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i : MaximalChart) : M.restrict (maximalChartOpen R i).ι ≅ structureModule (maximalChartOpen R i).toScheme := by
  let f := maximalChartInclusion R i
  let U := maximalChartOpen R i
  have hrange : Set.range U.ι ⊆ Set.range f := by
    rw [← Scheme.Hom.coe_opensRange U.ι, ← Scheme.Hom.coe_opensRange f, U.opensRange_ι]
    exact le_rfl
  let g := IsOpenImmersion.lift f U.ι hrange
  have hg : g ≫ f = U.ι := IsOpenImmersion.lift_fac f U.ι hrange
  let _ : IsOpenImmersion (g ≫ f) := hg.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
  let _ : IsOpenImmersion g := IsOpenImmersion.of_comp g f
  exact restrictionFactorization g f U.ι hg M ≪≫ restrictFrame g (frames i)

/-- Frames on the toric maximal charts give local rank-one frames. -/
theorem hasLocalFrames_of_maximalChartFrames {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) : HasLocalFrames M := by
  intro x
  obtain ⟨i, y, hy⟩ := maximalCharts_jointlySurjective R x
  exact ⟨maximalChartOpen R i, ⟨y, hy⟩, ⟨chartFrameOnOpen R frames i⟩⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def structureModuleOverPresentation {X : Scheme.{u}} (U : X.Opens) :
    ((structureModule X).over U).Presentation := by
  let S := X.ringCatSheaf.over U
  let e : SheafOfModules.free (R := S) (PUnit.{u + 1}) ≅ SheafOfModules.unit S :=
    coproductUniqueIso _
  let z : SheafOfModules.free (R := S) (PEmpty.{u + 1}) ⟶ SheafOfModules.free (PUnit.{u + 1}) := 0
  let hz : z ≫ e.hom = 0 := by simp [z]
  refine SheafOfModules.presentationOfIsCokernelFree z e.hom hz ?_
  refine CokernelCofork.IsColimit.ofπ' e.hom hz (fun f _ => ⟨e.inv ≫ f, ?_⟩)
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A module admitting frames on the toric maximal charts is quasi-coherent. -/
theorem isQuasicoherent_of_maximalChartFrames {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) : M.IsQuasicoherent := by
  refine (show M.QuasicoherentData from
    { I := MaximalChart
      X := maximalChartOpen R
      coversTop := ?_
      presentation := ?_ }).isQuasicoherent
  · rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x _
    obtain ⟨i, y, hy⟩ := maximalCharts_jointlySurjective R x
    exact le_iSup (maximalChartOpen R) i ⟨y, hy⟩
  · intro i
    let U := maximalChartOpen R i
    let X := toricScheme R
    let F := Scheme.Modules.overEquiv U
    let C := Scheme.Modules.overFunctorEquiv U
    let e : F.functor.obj (M.over U) ≅ F.functor.obj ((structureModule X).over U) :=
      C.app M ≪≫ chartFrameOnOpen R frames i ≪≫
        (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫ (C.app (structureModule X)).symm
    let E := F.fullyFaithfulFunctor.preimageIso e
    exact SheafOfModules.Presentation.ofIsIso E.inv (structureModuleOverPresentation U)

instance cocycleGluedModule_isQuasicoherent (c : ToricUnitCocycle R) : (cocycleGluedModule R c).IsQuasicoherent :=
  isQuasicoherent_of_maximalChartFrames R (cocycleGluedModuleChartFrames R c)

theorem cocycleGluedModule_hasLocalFrames (c : ToricUnitCocycle R) : HasLocalFrames (cocycleGluedModule R c) :=
  hasLocalFrames_of_maximalChartFrames R (cocycleGluedModuleChartFrames R c)

variable (K : Type u) [Field K]

/-- The geometric coordinates of the descended line bundle are those of its input cocycle. -/
theorem cocycleGluedModule_lineBundleCoordinates (c : ToricUnitCocycle K) :
    lineBundleCoordinates K (cocycleGluedModule K c) (cocycleGluedModule_hasLocalFrames K c) = c.coordinates := by
  let M := cocycleGluedModule K c
  let h := cocycleGluedModule_hasLocalFrames K c
  change (maximalChartFramesCocycle K (maximalChartFramesOfLocalFrames K M h)).coordinates = c.coordinates
  rw [maximalChartFramesCocycle_coordinates_of_iso K (Iso.refl M)
    (maximalChartFramesOfLocalFrames K M h) (cocycleGluedModuleChartFrames K c),
    cocycleGluedModuleChartFrames_cocycle]

/-- Every triple of Cartier coordinates is realized by a geometric line bundle. -/
theorem exists_lineBundleCoordinates (p : Ray) :
    ∃ (M : (toricScheme K).Modules) (hq : M.IsQuasicoherent) (hf : HasLocalFrames M),
      @lineBundleCoordinates K _ M hq hf = p := by
  let c := divisorUnitCocycle K (liftCoordinates p)
  refine ⟨cocycleGluedModule K c, inferInstance, cocycleGluedModule_hasLocalFrames K c, ?_⟩
  rw [cocycleGluedModule_lineBundleCoordinates]
  exact (ToricUnitCocycle.coordinates_divisor _).trans (classCoordinates_lift p)

/-- The line bundle of the invariant divisor representing the class `threeL`. -/
noncomputable def threeLLineBundle : (toricScheme K).Modules :=
  cocycleGluedModule K (divisorUnitCocycle K (fun i => -3 + 8 * boundaryDivisor 5 i))

theorem threeLLineBundle_hasLocalFrames : HasLocalFrames (threeLLineBundle K) :=
  cocycleGluedModule_hasLocalFrames K _

instance threeLLineBundle_isQuasicoherent : (threeLLineBundle K).IsQuasicoherent :=
  inferInstanceAs ((cocycleGluedModule K _).IsQuasicoherent)

theorem threeLLineBundle_coordinates :
    lineBundleCoordinates K (threeLLineBundle K) (threeLLineBundle_hasLocalFrames K) = threeL :=
  (cocycleGluedModule_lineBundleCoordinates K _).trans (ToricUnitCocycle.coordinates_divisor _)

/-- The geometric line bundle in the class `threeL` has only the zero global section. -/
theorem threeLLineBundle_globalSection_eq_zero (s : Γ(threeLLineBundle K, ⊤)) : s = 0 :=
  lineBundleCoordinates_threeL_globalSection_eq_zero K (threeLLineBundle K) (threeLLineBundle_hasLocalFrames K)
    (threeLLineBundle_coordinates K) s

/-- The Cartier coordinates classify rank-one locally free geometric modules up to isomorphism. -/
theorem lineBundleCoordinates_eq_iff_iso {M N : (toricScheme K).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (hM : HasLocalFrames M) (hN : HasLocalFrames N) :
    lineBundleCoordinates K M hM = lineBundleCoordinates K N hN ↔ Nonempty (M ≅ N) := by
  constructor
  · exact maximalChartFrames_iso_of_coordinates K (maximalChartFramesOfLocalFrames K M hM)
      (maximalChartFramesOfLocalFrames K N hN)
  · rintro ⟨e⟩
    exact lineBundleCoordinates_of_iso K hM hN e

/-- A quasi-coherent rank-one locally free module on the toric scheme. -/
structure ToricLineBundle where
  toModule : (toricScheme K).Modules
  quasicoherent : toModule.IsQuasicoherent
  localFrames : HasLocalFrames toModule

noncomputable def ToricLineBundle.coordinates (b : ToricLineBundle K) : Ray :=
  @lineBundleCoordinates K _ b.toModule b.quasicoherent b.localFrames

def toricLineBundleSetoid : Setoid (ToricLineBundle K) where
  r b d := Nonempty (b.toModule ≅ d.toModule)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

abbrev ToricLineBundleClass := Quotient (toricLineBundleSetoid K)

theorem ToricLineBundle.coordinates_eq_iff_iso (b d : ToricLineBundle K) :
    b.coordinates = d.coordinates ↔ Nonempty (b.toModule ≅ d.toModule) := by
  let _ := b.quasicoherent
  let _ := d.quasicoherent
  exact lineBundleCoordinates_eq_iff_iso K b.localFrames d.localFrames

noncomputable def toricLineBundleClassCoordinates : ToricLineBundleClass K → Ray :=
  Quotient.lift (ToricLineBundle.coordinates (K := K))
    (fun b d h => (ToricLineBundle.coordinates_eq_iff_iso K b d).mpr h)

theorem toricLineBundleClassCoordinates_bijective : Function.Bijective (toricLineBundleClassCoordinates K) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun b d h => ?_)
    exact Quotient.sound ((ToricLineBundle.coordinates_eq_iff_iso K b d).mp h)
  · intro p
    obtain ⟨M, hq, hf, hp⟩ := exists_lineBundleCoordinates K p
    exact ⟨Quotient.mk _ ⟨M, hq, hf⟩, hp⟩

/-- The set of line-bundle isomorphism classes is parametrized by three integers. -/
noncomputable def toricLineBundleClassCoordinatesEquiv : ToricLineBundleClass K ≃ Ray :=
  Equiv.ofBijective _ (toricLineBundleClassCoordinates_bijective K)

end Uniruledness.AppendixA
