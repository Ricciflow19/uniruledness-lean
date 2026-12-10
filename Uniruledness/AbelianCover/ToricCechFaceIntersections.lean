import Uniruledness.AppendixA.ToricFaceIntersections
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Affine intersections of the toric Čech cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

/-- The rays in common to every maximal chart of a finite family. -/
def cechCommonRays (J : Finset MaximalChart) : Finset (Fin 6) :=
  Finset.univ.filter fun a => ∀ i ∈ J, a ∈ chartFacets i

@[simp]
theorem mem_cechCommonRays {J : Finset MaximalChart} {a : Fin 6} :
    a ∈ cechCommonRays J ↔ ∀ i ∈ J, a ∈ chartFacets i := by
  simp [cechCommonRays]

/-- Every nonempty family has a common face in the toric fan. -/
def cechCommonFace (J : Finset MaximalChart) (hJ : J.Nonempty) : FanFace :=
  ⟨cechCommonRays J, by
    obtain ⟨i, hi⟩ := hJ
    exact ⟨i, fun a ha => mem_cechCommonRays.mp ha i hi⟩⟩

private theorem cechCommonFace_singleton (i : MaximalChart) :
    cechCommonFace {i} (Finset.singleton_nonempty i) = maximalFace i := by
  apply Subtype.ext
  ext a
  simp [cechCommonFace, maximalFace]

private theorem cechCommonFace_insert (i : MaximalChart) (J : Finset MaximalChart)
    (hJ : J.Nonempty) (hiJ : (insert i J).Nonempty) :
    cechCommonFace (insert i J) hiJ = fanFaceIntersection (maximalFace i) (cechCommonFace J hJ) := by
  apply Subtype.ext
  ext a
  simp [cechCommonFace, fanFaceIntersection, maximalFace]

universe u

variable (R : Type u) [CommRing R]

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

/-- The affine common-face chart is the intersection of any nonempty
finite family of maximal charts. -/
theorem cechCommonFace_opensRange (J : Finset MaximalChart) (hJ : J.Nonempty) :
    (toricFaceInclusion R (cechCommonFace J hJ)).opensRange =
      J.inf (fun i => (maximalChartInclusion R i).opensRange) := by
  induction J using Finset.induction_on with
  | empty => contradiction
  | insert i J hi ih =>
    by_cases hn : J.Nonempty
    · rw [cechCommonFace_insert i J hn hJ, toricFaceInclusion_opensRange_intersection,
        ih hn, Finset.inf_insert]
      rfl
    · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst J
      simp only [Finset.insert_empty, Finset.inf_singleton]
      exact congrArg (fun s : FanFace => (toricFaceInclusion R s).opensRange)
        (cechCommonFace_singleton i)

end Uniruledness.AbelianCover
