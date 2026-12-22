import Uniruledness.AbelianCover.NormalizationProjectiveKahlerExistence
import Uniruledness.AbelianCover.TranslationAtlasKahlerForm
import Uniruledness.AbelianCover.ProductKahlerFormAssembly
import Uniruledness.AbelianCover.NormalizationFermatProductKahlerSplitting

/-!
# Nonemptiness of the Kähler cone of every constructed example
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Set
open scoped ContDiff

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev E (m : ℕ) := V × W m

local instance existenceCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (p : Z) := chartAt V p
private abbrev A {M Y I : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : I → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The positive projective form of the threefold and the constant form
on the Fermat power give an actual positive closed (1,1) form on every
native product, including zero factors. -/
theorem normalizationFermatExample_exists_positiveClosedOneOneForm {m : ℕ} (F : FermatPowerConvexAtlas m) :
    ∃ form : closedChartTwoForms (C F) (A (C F)), form ∈ realOneOneChartForms (C F) (A (C F)) ∧
      ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x) := by
  obtain ⟨η,hη,hpη⟩ := normalizationComplexPoints_exists_positiveClosedOneOneForm
  obtain ⟨ξ,hξ,hpξ⟩ := translationAtlas_exists_positiveClosedOneOneForm F.chart F.derivative_transition
  let form := productClosedChartTwoFormAssembly normalizationComplexPoints_chartTransition_analyticAt
    F.analyticTransition (mem_chart_source V) F.mem_source η ξ
  have h := productClosedChartTwoFormAssembly_kahler normalizationComplexPoints_chartTransition_analyticAt
    F.analyticTransition (mem_chart_source V) F.mem_source η ξ hη hξ hpη hpξ
  exact ⟨form,h.1,h.2⟩

/-- In every constructed dimension the actual Kähler cone is nonempty. -/
theorem normalizationFermatExample_kahlerCone_nonempty {m : ℕ} (F : FermatPowerConvexAtlas m) :
    (kahlerChartClasses (C F) (A (C F))).Nonempty := by
  obtain ⟨form,hJ,hPos⟩ := normalizationFermatExample_exists_positiveClosedOneOneForm F
  exact ⟨Submodule.Quotient.mk form,form,hJ,hPos,rfl⟩

end

end Uniruledness.AbelianCover
