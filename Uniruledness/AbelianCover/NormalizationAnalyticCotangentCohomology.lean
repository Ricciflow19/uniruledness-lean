import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas

/-!
# Analytic cotangent cohomology of the normalization
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Abelian TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T := TopCat.of Z
private abbrev J := Opens.grothendieckTopology T
private abbrev C := TopCat.Sheaf (ModuleCat ℂ) T

local instance analyticCotangentCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance analyticCotangentHasExt : HasExt.{0} C := hasExt_of_enoughInjectives C

/-- The cotangent sheaf on the actual complex analytic threefold. -/
def normalizationAnalyticCotangentSheaf : C :=
  holomorphicCotangentSheaf (chartAt V)

/-- The complex vector space of first analytic cotangent cohomology. -/
abbrev normalizationAnalyticCotangentHOne :=
  Ext ((constantSheaf J (ModuleCat ℂ)).obj (ModuleCat.of ℂ ℂ)) normalizationAnalyticCotangentSheaf 1

end

end Uniruledness.AbelianCover
