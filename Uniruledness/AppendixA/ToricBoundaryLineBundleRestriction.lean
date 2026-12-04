import Uniruledness.AppendixA.ToricBoundaryLineBundle
import Uniruledness.AppendixA.ModulePullbackUnit

/-!
# Triviality of H on the zero boundary

The global section of H from the constant Laurent polynomial induces
an isomorphism on the ray-zero boundary, checked on the maximal charts
that meet that boundary.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable (K : Type u) [Field K]

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryZeroChart_hasRay (i : MaximalChart)
    (z : ((maximalChartCover K).pullback₁ (rayBoundaryInclusion K 0)).X i) :
    0 ∈ chartFacets i := by
  let C := maximalChartCover K
  let g := rayBoundaryInclusion K 0
  let V := C.pullback₁ g
  let p := V.f i
  let q := C.pullbackHom g i
  have hpq : p ≫ g = q ≫ C.f i := pullback.condition
  have he : g (p z) = C.f i (q z) :=
    congrArg (fun a : V.X i ⟶ toricScheme K => a z) hpq
  have hz : C.f i (q z) ∈ rayBoundarySet K 0 := by
    rw [← rayBoundaryInclusion_range, ← he]
    exact ⟨p z, rfl⟩
  have hlocal := (maximalChartInclusion_mem_rayBoundarySet_iff K 0 i (q z)).mp hz
  by_contra hn
  rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl hn] at hlocal
  exact hlocal

private noncomputable def boundaryZeroChartCover : (rayBoundary K 0).OpenCover where
  I₀ := {i : MaximalChart // 0 ∈ chartFacets i}
  X i := ((maximalChartCover K).pullback₁ (rayBoundaryInclusion K 0)).X i.val
  f i := ((maximalChartCover K).pullback₁ (rayBoundaryInclusion K 0)).f i.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    let B : (rayBoundary K 0).OpenCover := (maximalChartCover K).pullback₁ (rayBoundaryInclusion K 0)
    refine ⟨?_, ?_⟩
    · intro x
      let i := B.idx x
      obtain ⟨y, hy⟩ := B.covers x
      exact ⟨⟨i, boundaryZeroChart_hasRay K i y⟩, y, hy⟩
    · intro i
      let _ := maximalChartInclusion_isOpenImmersion K i.val
      change IsOpenImmersion (pullback.fst (rayBoundaryInclusion K 0) (maximalChartInclusion K i.val))
      infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- On the reduced ray-zero boundary the line bundle H is trivial. -/
theorem hLineBundle_pullback_boundaryZero_trivial :
    Nonempty ((Scheme.Modules.pullback (rayBoundaryInclusion K 0)).obj (hLineBundle K) ≅
      structureModule (rayBoundary K 0)) := by
  obtain ⟨x, hx⟩ := hLineBundle_exists_boundaryZeroSection K
  let g := rayBoundaryInclusion K 0
  let M := hLineBundle K
  let φ := globalSectionHom M x
  let Φ := (Scheme.Modules.pullback g).map φ
  let B := boundaryZeroChartCover K
  have hB (i : B.I₀) : IsIso ((Scheme.Modules.restrictFunctor (B.f i)).map Φ) := by
    let j := B.f i
    let f := maximalChartInclusion K i.val
    let q := (maximalChartCover K).pullbackHom g i.val
    let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (B.f i))
    let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i.val
    have h : j ≫ g = q ≫ f := pullback.condition
    let F := Scheme.Modules.pullback g ⋙ Scheme.Modules.restrictFunctor j
    let G := Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback q
    let η : F ≅ G :=
      Functor.isoWhiskerLeft (Scheme.Modules.pullback g) (Scheme.Modules.restrictFunctorIsoPullback j) ≪≫
      Scheme.Modules.pullbackComp j g ≪≫ Scheme.Modules.pullbackCongr h ≪≫
        (Scheme.Modules.pullbackComp q f).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback f).symm (Scheme.Modules.pullback q)
    let _ : IsIso ((Scheme.Modules.restrictFunctor f).map φ) := hx i.val i.property
    let _ : IsIso (G.map φ) := by
      change IsIso ((Scheme.Modules.pullback q).map ((Scheme.Modules.restrictFunctor f).map φ))
      infer_instance
    have hn : F.map φ ≫ η.hom.app M = η.hom.app (structureModule (toricScheme K)) ≫ G.map φ :=
      η.hom.naturality φ
    let _ : IsIso (F.map φ ≫ η.hom.app M) := hn.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right (F.map φ) (η.hom.app M)
  let _ : IsIso Φ := schemeModule_isIso_of_openCover B Φ hB
  exact ⟨(asIso Φ).symm ≪≫ pullbackStructureModuleIso g⟩

end Uniruledness.AppendixA
