import Uniruledness.AppendixA.ModuleGlobalFrames
import Uniruledness.AppendixA.ToricSectionGluing

/-!
# Triviality in the zero Cartier class

If the three Cartier coordinates vanish, one can rescale a compatible
family of chart generators and glue it to a global trivialization.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
private theorem module_trivial_of_unit_chart_coordinates {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤))
    (hx : ∀ i, IsUnit (maximalChartSectionCoordinate R frames x i)) :
    Nonempty (M ≅ structureModule (toricScheme R)) := by
  let C := maximalChartCover R
  let φ := globalSectionHom M x
  have hchart (i : C.I₀) : IsIso ((Scheme.Modules.restrictFunctor (C.f i)).map φ) := by
    let A := CommRingCat.of (ChartRing R (chartFacets i))
    let f : Spec A ⟶ toricScheme R := C.f i
    let _ : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (C.f i))
    let F := Scheme.Modules.restrictFunctor f
    let e := Scheme.Modules.restrictUnitIso f
    let ψ : structureModule (Spec A) ⟶ structureModule (Spec A) := e.inv ≫ F.map φ ≫ (frames i).hom
    have hsc : (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A) ψ) =
        maximalChartSectionCoordinate R frames x i := by
      change (Scheme.ΓSpecIso A).hom ((frames i).hom.app ⊤
        (φ.app (f ''ᵁ ⊤) ((f.appIso ⊤).inv (1 : Γ(Spec A, ⊤))))) = _
      rw [map_one, globalSectionHom_app_one] <;> rfl
    obtain ⟨v, hv⟩ := hx i
    let w := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom v
    have hw : structureModuleHomScalar (Spec A) ψ = (w : Γ(Spec A, ⊤)) := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective
      exact hsc.trans (hv.symm.trans ((Scheme.ΓSpecIso A).inv_hom_id_apply (v : A)).symm)
    have hp : ψ = (structureModuleIsoOfUnit (Spec A) w).hom := by
      apply structureModuleHomScalar_injective (Spec A)
      exact hw.trans (structureModuleHomScalar_multiply (Spec A) w).symm
    let _ : IsIso ψ := hp.symm ▸ inferInstanceAs (IsIso (structureModuleIsoOfUnit (Spec A) w).hom)
    let _ : IsIso (F.map φ ≫ (frames i).hom) := IsIso.of_isIso_comp_left e.inv _
    exact IsIso.of_isIso_comp_right (F.map φ) (frames i).hom
  let _ := schemeModule_isIso_of_openCover C φ hchart
  exact ⟨(asIso φ).symm⟩

private noncomputable def zeroDivisorSection : (divisorUnitCocycle R (0 : InvariantDivisor)).Section where
  onChart _ := 1
  compatible i j := by
    have h : (divisorUnitCocycle R (0 : InvariantDivisor)).unit i j = 1 := by
      change divisorTransition R (0 : InvariantDivisor)
        (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) Finset.inter_subset_right = 1
      unfold divisorTransition
      apply characterUnit_eq_one_of_zero
      simp [divisorLocalCharacter, fromChartCoordinates]
    simp [h]

/-- A chart-trivialized module of Cartier coordinates zero is isomorphic to the structure module. -/
theorem maximalChartFramesCocycle_trivial_of_coordinates_zero [IsDomain R] {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (h : (maximalChartFramesCocycle R frames).coordinates = ⟨0, 0, 0⟩) :
    Nonempty (M ≅ structureModule (toricScheme R)) := by
  let c := maximalChartFramesCocycle R frames
  let d := divisorUnitCocycle R (0 : InvariantDivisor)
  have hd : d.coordinates = ⟨0, 0, 0⟩ := by
    change (divisorUnitCocycle R (0 : InvariantDivisor)).coordinates = _
    rw [ToricUnitCocycle.coordinates_divisor]
    decide
  obtain ⟨a, ha⟩ := (c.scalarGauge_iff_coordinates d).mpr (h.trans hd.symm)
  let σ := (zeroDivisorSection R).changeFrame a ha
  let E := globalSectionsEquivCocycle R frames
  let x := E.symm σ
  apply module_trivial_of_unit_chart_coordinates R frames x
  intro i
  have he := congrArg (fun t : c.Section => t.onChart i) (E.apply_symm_apply σ)
  change maximalChartSectionCoordinate R frames x i = σ.onChart i at he
  rw [he]
  change IsUnit ((algebraMap R (ChartRing R (chartFacets i)) (a i : R)) * 1)
  rw [mul_one]
  exact (a i).isUnit.map _

theorem lineBundleCoordinates_trivial_of_zero (K : Type u) [Field K] (M : (toricScheme K).Modules)
    [M.IsQuasicoherent] (h : HasLocalFrames M) (hzero : lineBundleCoordinates K M h = ⟨0, 0, 0⟩) :
    Nonempty (M ≅ structureModule (toricScheme K)) :=
  maximalChartFramesCocycle_trivial_of_coordinates_zero K (maximalChartFramesOfLocalFrames K M h) hzero

end Uniruledness.AppendixA
