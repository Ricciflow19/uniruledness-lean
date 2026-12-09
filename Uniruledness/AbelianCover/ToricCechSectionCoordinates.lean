import Uniruledness.AbelianCover.ToricFaceSectionCoordinates
import Uniruledness.AbelianCover.ToricCechFaceIntersections
import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# Čech cochain coordinates for the actual toric module sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

/-- The open sets of the maximal toric chart cover. -/
noncomputable abbrev toricCechChartOpen (i : MaximalChart) : (toricScheme R).Opens :=
  (maximalChartInclusion R i).opensRange

theorem toricCechChartOpen_iSup : iSup (toricCechChartOpen R) = ⊤ :=
  (maximalChartCover R).iSup_opensRange

private theorem commonRays_subset_chart {J : Finset MaximalChart} {i : MaximalChart}
    (hi : i ∈ J) : cechCommonRays J ⊆ chartFacets i := fun a ha => mem_cechCommonRays.mp ha i hi

private theorem commonRays_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

private theorem cechFaceOpen_eq (J : Finset MaximalChart) (hJ : J.Nonempty) :
    toricFaceOpen R (cechCommonFace J hJ) = J.inf (toricCechChartOpen R) :=
  (toricFaceInclusion R _).image_top_eq_opensRange.trans (cechCommonFace_opensRange R J hJ)

theorem cechOpen_le {J T : Finset MaximalChart} (h : J ⊆ T) :
    T.inf (toricCechChartOpen R) ≤ J.inf (toricCechChartOpen R) := by
  apply Finset.le_inf
  intro i hi
  exact Finset.inf_le (h hi)

/-- Read a section on a finite chart intersection in a frame drawn from
one of its charts. -/
noncomputable def toricCechSectionCoordinate {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (J : Finset MaximalChart) (hJ : J.Nonempty)
    (i : MaximalChart) (hi : i ∈ J) :
    Γ(M, J.inf (toricCechChartOpen R)) ≃+ ChartRing R (cechCommonRays J) :=
  let f := M.presheaf.map (eqToHom (cechFaceOpen_eq R J hJ)).op
  (AddEquiv.ofBijective f.hom (ConcreteCategory.bijective_of_isIso f)).trans
    (toricFaceSectionCoordinate R frames i (cechCommonFace J hJ) (commonRays_subset_chart hi))

set_option backward.isDefEq.respectTransparency false in
theorem toricCechSectionCoordinate_restrict {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (J T : Finset MaximalChart) (hJ : J.Nonempty) (hT : T.Nonempty)
    (h : J ⊆ T) (i : MaximalChart) (hi : i ∈ J)
    (x : Γ(M, J.inf (toricCechChartOpen R))) :
    toricCechSectionCoordinate R frames T hT i (h hi) (moduleRes M (cechOpen_le R h) x) =
      restrictChartRing R (commonRays_subset h) (toricCechSectionCoordinate R frames J hJ i hi x) := by
  let s := cechCommonFace T hT
  let t := cechCommonFace J hJ
  have hOpen : toricFaceOpen R s ≤ toricFaceOpen R t := by
    rw [cechFaceOpen_eq R T hT, cechFaceOpen_eq R J hJ]
    exact cechOpen_le R h
  change toricFaceSectionCoordinate R frames i s (commonRays_subset_chart (h hi))
    (M.presheaf.map (eqToHom (cechFaceOpen_eq R T hT)).op (moduleRes M (cechOpen_le R h) x)) =
    restrictChartRing R (commonRays_subset h) (toricFaceSectionCoordinate R frames i t
      (commonRays_subset_chart hi) (M.presheaf.map (eqToHom (cechFaceOpen_eq R J hJ)).op x))
  let y := M.presheaf.map (eqToHom (cechFaceOpen_eq R J hJ)).op x
  calc
    _ = toricFaceSectionCoordinate R frames i s (commonRays_subset_chart (h hi))
          (moduleRes M hOpen y) := by
      apply congrArg (toricFaceSectionCoordinate R frames i s (commonRays_subset_chart (h hi)))
      dsimp only [y]
      simp only [moduleRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have hMap : (homOfLE (cechOpen_le R h)).op ≫ (eqToHom (cechFaceOpen_eq R T hT)).op =
          (eqToHom (cechFaceOpen_eq R J hJ)).op ≫ (homOfLE hOpen).op := Subsingleton.elim _ _
      exact (congrArg (fun p => M.presheaf.map p x) hMap).trans
        (congrArg (fun p => p x) (M.presheaf.map_comp
          (eqToHom (cechFaceOpen_eq R J hJ)).op (homOfLE hOpen).op))
    _ = _ := toricFaceSectionCoordinate_restrict R frames i s t (commonRays_subset h)
      (commonRays_subset_chart hi) hOpen y

theorem toricCechSectionCoordinate_cartierTransition (d : InvariantDivisor)
    (J : Finset MaximalChart) (hJ : J.Nonempty) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J)
    (x : Γ(cocycleGluedModule R (divisorUnitCocycle R d), J.inf (toricCechChartOpen R))) :
    let F := cocycleGluedModuleChartFrames R (divisorUnitCocycle R d)
    toricCechSectionCoordinate R F J hJ i hi x =
      (divisorTransition R d (commonRays_subset_chart hi) (commonRays_subset_chart hj) :
        ChartRing R (cechCommonRays J)) * toricCechSectionCoordinate R F J hJ j hj x :=
  toricFaceSectionCoordinate_cartierTransition R d (cechCommonFace J hJ) i j
    (commonRays_subset_chart hi) (commonRays_subset_chart hj)
    ((cocycleGluedModule R (divisorUnitCocycle R d)).presheaf.map
      (eqToHom (cechFaceOpen_eq R J hJ)).op x)

end Uniruledness.AbelianCover
