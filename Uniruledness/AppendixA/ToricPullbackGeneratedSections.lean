import Uniruledness.AppendixA.ModulePullbackUnit
import Uniruledness.AppendixA.ToricDescendedLineBundles
import Uniruledness.AppendixA.ToricGeometricGeneration

/-!
# Pullbacks of chart-generating global sections

A section that trivializes a maximal toric chart pulls back to a
section that trivializes its inverse-image chart.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- Global sections trivialize the inverse images of the maximal charts under any pullback. -/
theorem hasGlobalSectionFrames_pullbackChart {Y : Scheme.{u}} (g : Y ⟶ toricScheme K)
    {M : (toricScheme K).Modules} (hM : HasGlobalSectionFrames K M)
    (i : ((maximalChartCover K).pullback₁ g).I₀) :
    ∃ s : Γ((Scheme.Modules.pullback g).obj M, ⊤),
      IsIso ((Scheme.Modules.restrictFunctor (((maximalChartCover K).pullback₁ g).f i)).map
        (globalSectionHom ((Scheme.Modules.pullback g).obj M) s)) := by
  let C := maximalChartCover K
  let f := maximalChartInclusion K i
  let j := (C.pullback₁ g).f i
  let q := C.pullbackHom g i
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion ((C.pullback₁ g).f i))
  have h : j ≫ g = q ≫ f := pullback.condition
  obtain ⟨x, hx⟩ := hM i
  let φ := globalSectionHom M x
  let _ : IsIso ((Scheme.Modules.restrictFunctor f).map φ) := hx
  let _ : IsIso ((Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.pullback g).map φ)) :=
    restrictPullbackMap_isIso_of_commSq j g q f h φ
  let ψ := (pullbackStructureModuleIso g).inv ≫ (Scheme.Modules.pullback g).map φ
  let E := globalSectionHomEquiv ((Scheme.Modules.pullback g).obj M)
  refine ⟨E.symm ψ, ?_⟩
  change IsIso ((Scheme.Modules.restrictFunctor j).map (E (E.symm ψ)))
  rw [E.apply_symm_apply]
  change IsIso ((Scheme.Modules.restrictFunctor j).map
    ((pullbackStructureModuleIso g).inv ≫ (Scheme.Modules.pullback g).map φ))
  rw [Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A chart-generating line bundle has a nonzero section after pullback to a nonempty scheme. -/
theorem hasNonzeroSection_of_hasGlobalSectionFrames_pullback {Y : Scheme.{u}} [Nonempty Y]
    (g : Y ⟶ toricScheme K) {M : (toricScheme K).Modules} (hM : HasGlobalSectionFrames K M) :
    ∃ s : Γ((Scheme.Modules.pullback g).obj M, ⊤), s ≠ 0 := by
  let C : Y.OpenCover := (maximalChartCover K).pullback₁ g
  let y : Y := Classical.choice inferInstance
  let i := C.idx y
  obtain ⟨z, _⟩ := C.covers y
  obtain ⟨s, hs⟩ := hasGlobalSectionFrames_pullbackChart K g hM i
  refine ⟨s, ?_⟩
  intro hz
  let j := C.f i
  let N := (Scheme.Modules.pullback g).obj M
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (C.f i))
  let F := Scheme.Modules.restrictFunctor j
  have hzero : globalSectionHom N s = 0 := by
    rw [hz]
    let E := globalSectionHomEquiv N
    apply E.symm.injective
    change E.symm (E 0) = E.symm 0
    rw [E.symm_apply_apply]
    change 0 = (0 : structureModule Y ⟶ N).app ⊤ (1 : Γ(Y, ⊤))
    simp
  let _ : IsIso (F.map (globalSectionHom N s)) := hs
  let α := (Scheme.Modules.restrictUnitIso j).inv ≫ F.map (globalSectionHom N s)
  let _ : IsIso α := inferInstance
  have hα : α = 0 := by
    change (Scheme.Modules.restrictUnitIso j).inv ≫ F.map (globalSectionHom N s) = 0
    rw [hzero, F.map_zero, comp_zero]
  have h10 : (1 : Γ(C.X i, ⊤)) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (α.app ⊤)).injective
    simp [hα]
  have hb := congrArg (fun t : Γ(C.X i, ⊤) => (C.X i).evaluation ⊤ z trivial t) h10
  apply (one_ne_zero : (1 : (C.X i).residueField z) ≠ 0)
  simpa only [map_one, map_zero] using hb

/-- Nonnegative Cartier coordinates give a nonzero section on every nonempty pullback. -/
theorem ToricLineBundle.hasNonzeroSection_pullback {Y : Scheme.{u}} [Nonempty Y]
    (b : ToricLineBundle K) (g : Y ⟶ toricScheme K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z) :
    ∃ s : Γ((Scheme.Modules.pullback g).obj b.toModule, ⊤), s ≠ 0 := by
  let _ := b.quasicoherent
  exact hasNonzeroSection_of_hasGlobalSectionFrames_pullback K g
    ((hasGlobalSectionFrames_iff_nonnegative K b.toModule b.localFrames).mpr hb)

end Uniruledness.AppendixA
