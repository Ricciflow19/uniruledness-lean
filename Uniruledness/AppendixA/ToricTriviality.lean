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

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

set_option backward.isDefEq.respectTransparency false in
/-- A section trivializes a chart precisely when its coordinate in a chart frame is a unit. -/
/-- A section trivializes a chart exactly when its coordinate is a unit. -/
theorem chartSectionHom_isIso_iff_isUnit {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤)) (i : MaximalChart) :
    IsIso ((Scheme.Modules.restrictFunctor (maximalChartInclusion R i)).map (globalSectionHom M x)) ↔
      IsUnit (maximalChartSectionCoordinate R frames x i) := by
  let A := CommRingCat.of (ChartRing R (chartFacets i))
  let f : Spec A ⟶ toricScheme R := maximalChartInclusion R i
  let F := Scheme.Modules.restrictFunctor f
  let e := Scheme.Modules.restrictUnitIso f
  let φ := globalSectionHom M x
  let ψ : structureModule (Spec A) ⟶ structureModule (Spec A) := e.inv ≫ F.map φ ≫ (frames i).hom
  have hsc : (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A) ψ) =
      maximalChartSectionCoordinate R frames x i := by
    change (Scheme.ΓSpecIso A).hom ((frames i).hom.app ⊤
      (φ.app (f ''ᵁ ⊤) ((f.appIso ⊤).inv (1 : Γ(Spec A, ⊤))))) = _
    rw [map_one, globalSectionHom_app_one]
    rfl
  constructor
  · intro h
    let _ : IsIso (F.map φ) := h
    let _ : IsIso ψ := by dsimp only [ψ]; infer_instance
    have hu : IsUnit (structureModuleHomScalar (Spec A) ψ) :=
      (structureModuleIsoUnit (Spec A) (asIso ψ)).isUnit
    rw [← hsc]
    exact hu.map (Scheme.ΓSpecIso A).hom.hom
  · rintro ⟨v, hv⟩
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

set_option backward.isDefEq.respectTransparency false in
private theorem module_trivial_of_unit_chart_coordinates {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤))
    (hx : ∀ i, IsUnit (maximalChartSectionCoordinate R frames x i)) :
    Nonempty (M ≅ structureModule (toricScheme R)) := by
  let C := maximalChartCover R
  let φ := globalSectionHom M x
  have hchart (i : C.I₀) : IsIso ((Scheme.Modules.restrictFunctor (C.f i)).map φ) :=
    (chartSectionHom_isIso_iff_isUnit R frames x i).mpr (hx i)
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

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

private noncomputable def trivialChartFrames : MaximalChartFrames R (structureModule (toricScheme R)) :=
  fun i => Scheme.Modules.restrictUnitIso (maximalChartInclusion R i)

set_option backward.isDefEq.respectTransparency false in
private theorem trivialChartFrame_face (s : FanFace) (i : MaximalChart) (hi : s.val ⊆ chartFacets i) :
    restrictChartFrame R (trivialChartFrames R) i s hi = Scheme.Modules.restrictUnitIso (toricFaceInclusion R s) := by
  let f := faceMap R hi
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  let e := Iso.refl (structureModule (toricScheme R))
  have hg : restrictFrame g e = Scheme.Modules.restrictUnitIso g := by simp [restrictFrame, e]
  have hk : restrictFrame k e = Scheme.Modules.restrictUnitIso k := by simp [restrictFrame, e]
  let he : f ≫ g = k := faceMap_comp_maximalChartInclusion R s i hi
  change restrictionFactorization f g k he (structureModule (toricScheme R)) ≪≫
    restrictFrame f (Scheme.Modules.restrictUnitIso g) = Scheme.Modules.restrictUnitIso k
  rw [← hg, restrictFrame_onFactorization, hk]

set_option backward.isDefEq.respectTransparency false in
private theorem trivialChartFrames_coordinates_zero [IsDomain R] :
    (maximalChartFramesCocycle R (trivialChartFrames R)).coordinates = ⟨0, 0, 0⟩ := by
  let c := maximalChartFramesCocycle R (trivialChartFrames R)
  let d := divisorUnitCocycle R (0 : InvariantDivisor)
  have hd : d.coordinates = ⟨0, 0, 0⟩ := by
    change (divisorUnitCocycle R (0 : InvariantDivisor)).coordinates = _
    rw [ToricUnitCocycle.coordinates_divisor]
    decide
  refine ((ToricUnitCocycle.exponents_eq_iff_coordinates c d).mp ?_).trans hd
  intro i j
  have hu : c.unit i j = 1 := by
    change (maximalChartFramesCocycle R (trivialChartFrames R)).unit i j = 1
    rw [maximalChartFramesCocycle_unit_eq_changeFrame, trivialChartFrame_face, trivialChartFrame_face]
    let e := Scheme.Modules.restrictUnitIso (toricFaceInclusion R (overlapFace i j))
    apply Units.ext
    change (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R (chartOverlap i j)))).hom
      (structureModuleHomScalar _ (e.inv ≫ e.hom)) = 1
    rw [e.inv_hom_id]
    exact (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R (chartOverlap i j)))).hom.hom.map_one
  change chartUnitExponent R (c.unit i j) = (divisorUnitCocycle R (0 : InvariantDivisor)).exponent i j
  rw [hu, chartUnitExponent_one, ToricUnitCocycle.exponent_divisor]
  simp [divisorLocalCharacter, fromChartCoordinates]

/-- A geometric line bundle is trivial exactly when its Cartier coordinates vanish. -/
theorem lineBundleCoordinates_zero_iff_trivial (K : Type u) [Field K] (M : (toricScheme K).Modules)
    [M.IsQuasicoherent] (h : HasLocalFrames M) : lineBundleCoordinates K M h = ⟨0, 0, 0⟩ ↔
      Nonempty (M ≅ structureModule (toricScheme K)) := by
  refine ⟨lineBundleCoordinates_trivial_of_zero K M h, ?_⟩
  rintro ⟨e⟩
  exact (maximalChartFramesCocycle_coordinates_of_iso K e (maximalChartFramesOfLocalFrames K M h)
    (trivialChartFrames K)).trans (trivialChartFrames_coordinates_zero K)

end Uniruledness.AppendixA
