import Uniruledness.AbelianCover.ExplicitBranchCommonFaceTransition
import Uniruledness.AbelianCover.ExplicitBranchFirstChart
import Uniruledness.AbelianCover.LogCotangentEquationUnits

/-!
# The logarithmic module of the explicit branches in common-face frames
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

theorem hBranchSection_toTorus_ne_zero (b : Fin 4) : (hBranchSection K b).toTorus ≠ 0 := by
  intro h
  apply (hBranchSection_firstChart_prime K b).ne_zero
  apply sectionOnTorus_injective K (boundaryDivisor 5) 0 (chartFacets 0)
  rw [(hBranchSection K b).toTorus_onChart, h, map_zero]

theorem hBranchOnFace_ne_zero (b : Fin 4) (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    restrictChartRing K hi (hBranchChartSections K i b) ≠ 0 := by
  intro h
  have he := sectionOnTorus_restrict K (boundaryDivisor 5) i hi ((hBranchSection K b).onChart i)
  change restrictChartRing K hi ((hBranchSection K b).onChart i) = 0 at h
  rw [h, map_zero, (hBranchSection K b).toTorus_onChart] at he
  exact hBranchSection_toTorus_ne_zero K b he.symm

/-- A subset of the four branch equations defines a logarithmic module on
the common face independently of the maximal chart used to read them. -/
theorem hBranchFaceLogCotangent_eq (i j : MaximalChart) (s : FanFace) (B : Finset (Fin 4))
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    let A := ChartRing K s.val
    equationLogCotangent K A (FractionRing A)
        (fun b : B => restrictChartRing K hi (hBranchChartSections K i b.val)) =
      equationLogCotangent K A (FractionRing A)
        (fun b : B => restrictChartRing K hj (hBranchChartSections K j b.val)) := by
  let A := ChartRing K s.val
  let t (b : B) : A := restrictChartRing K hj (hBranchChartSections K j b.val)
  let v := divisorTransition K (boundaryDivisor 5) hi hj
  have he : (fun b : B => restrictChartRing K hi (hBranchChartSections K i b.val)) =
      fun b => (v : A) * t b := by
    funext b
    exact (congrFun (hBranchFaceSections_transition K i j s hi hj) b.val).symm
  rw [he]
  exact equationLogCotangent_scale K A (FractionRing A) t
    (fun b => hBranchOnFace_ne_zero K b.val j s hj) (fun _ => v)

end

end Uniruledness.AbelianCover
