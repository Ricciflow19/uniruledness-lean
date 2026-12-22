import Uniruledness.AbelianCover.GlobalSectionFrameNonvanishing
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.ToricNefPullbackCartier

/-!
# Simultaneous nonvanishing of nef toric line sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

noncomputable section

universe u v

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} (E : SchemeLineFrame M U)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A global section that generates the module over the open has unit
coefficient in any line frame on that open. -/
theorem lineFrameGlobalCoefficient_isUnit_of_surjective (s : Γ(M,⊤))
    (h : Function.Surjective ((globalSectionHom M s).app U)) :
    IsUnit (lineFrameGlobalCoefficient E s) := by
  let a := lineFrameGlobalCoefficient E s
  obtain ⟨b,hb⟩ := h E.sectionValue
  let c : Γ(X,U) := b
  have he := Scheme.Modules.Hom.app_smul (globalSectionHom M s) c (1 : Γ(X,U))
  change (globalSectionHom M s).app U (c * (1 : Γ(X,U))) =
    c • (globalSectionHom M s).app U (1 : Γ(X,U)) at he
  rw [mul_one,globalSectionHom_app_one] at he
  change (globalSectionHom M s).app U c = E.sectionValue at hb
  change _ = c • moduleSectionRestriction M (le_top : U ≤ ⊤) s at he
  rw [← lineFrameGlobalCoefficient_spec E s,smul_smul,hb] at he
  have hba : c * a = 1 := by
    apply (E.isGenerator U le_rfl).injective
    simpa [moduleSectionRestriction] using he.symm
  exact ⟨⟨a,c,by rw [mul_comm,hba],hba⟩,rfl⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A section trivializing an open immersion chart generates its
sections over the range open. -/
theorem globalSectionHom_app_surjective_of_restrict_isIso {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (s : Γ(M,⊤))
    (h : IsIso ((Scheme.Modules.restrictFunctor j).map (globalSectionHom M s))) :
    Function.Surjective ((globalSectionHom M s).app j.opensRange) := by
  rw [← j.image_top_eq_opensRange]
  letI := h
  have hApp := ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictFunctor j).map (globalSectionHom M s)).app ⊤)
  exact hApp.surjective

variable (K : Type u) [Field K]
local instance toricChartImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

/-- The opens of the actual maximal toric charts. -/
def toricMaximalChartOpen (i : MaximalChart) : (toricScheme K).Opens :=
  (maximalChartInclusion K i).opensRange

variable (b : ToricLineBundle K)

/-- A trivialization on the actual open of each maximal toric chart. -/
def toricMaximalChartTrivialization (i : MaximalChart) :
    b.toModule.restrict (toricMaximalChartOpen K i).ι ≅
      structureModule (toricMaximalChartOpen K i).toScheme := by
  letI := b.quasicoherent
  exact schemeLineTrivializationOfSubopen b.toModule (maximalChartInclusion K i)
    (maximalChartFramesOfLocalFrames K b.toModule b.localFrames i)
    (toricMaximalChartOpen K i) le_rfl

/-- The section frame corresponding to the chart trivialization. -/
def toricMaximalChartLineFrame (i : MaximalChart) :
    SchemeLineFrame b.toModule (toricMaximalChartOpen K i) :=
  schemeLineFrameOfTrivialization b.toModule (toricMaximalChartOpen K i)
    (toricMaximalChartTrivialization K b i)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Nef toric lines have a global section whose regular coordinate
in any prescribed maximal chart frame is a unit. -/
theorem exists_toricMaximalChartSection_unit
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)
    (i : MaximalChart) :
    ∃ s : Γ(b.toModule,⊤), IsUnit (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i) s) := by
  letI := b.quasicoherent
  have hM : HasGlobalSectionFrames K b.toModule :=
    (hasGlobalSectionFrames_iff_nonnegative K b.toModule b.localFrames).mpr hb
  obtain ⟨s,hs⟩ := hM i
  exact ⟨s,lineFrameGlobalCoefficient_isUnit_of_surjective (toricMaximalChartLineFrame K b i) s
    (globalSectionHom_app_surjective_of_restrict_isIso (maximalChartInclusion K i) s hs)⟩

/-- For every toric point choose an actual maximal chart containing it. -/
def toricPointChartIndex (y : toricScheme K) : MaximalChart :=
  (maximalChartCover K).idx y

theorem toricPointChartIndex_mem (y : toricScheme K) :
    y ∈ toricMaximalChartOpen K (toricPointChartIndex K y) := by
  obtain ⟨z,hz⟩ := (maximalChartCover K).covers y
  exact ⟨z,hz⟩

variable [Infinite K]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nef toric line has a section nonvanishing at any prescribed
finite set of actual scheme points, including nonclosed points. -/
theorem exists_toricNefSection_nonvanishing (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)
    (T : Finset (toricScheme K)) :
    ∃ s : Γ(b.toModule,⊤), ∀ y ∈ T,
      (toricScheme K).evaluation (toricMaximalChartOpen K (toricPointChartIndex K y)) y
        (toricPointChartIndex_mem K y)
        (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b (toricPointChartIndex K y)) s) ≠ 0 := by
  apply exists_globalSection_nonvanishing K (toricStructureMap K)
    (fun y : toricScheme K => y) (fun y => toricMaximalChartOpen K (toricPointChartIndex K y))
    (fun y => toricMaximalChartLineFrame K b (toricPointChartIndex K y))
    (toricPointChartIndex_mem K) T
  intro y hy
  obtain ⟨s,hs⟩ := exists_toricMaximalChartSection_unit K b hb (toricPointChartIndex K y)
  exact ⟨s,(hs.map ((toricScheme K).evaluation _ y (toricPointChartIndex_mem K y)).hom).ne_zero⟩

end

end Uniruledness.AbelianCover
