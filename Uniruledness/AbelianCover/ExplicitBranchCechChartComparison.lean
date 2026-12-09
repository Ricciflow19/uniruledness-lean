import Uniruledness.AbelianCover.ExplicitBranchFaceZeroSchemes
import Uniruledness.AbelianCover.ToricSectionCechEquations

/-!
# Compatible principal charts for the actual branch divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchCechBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private theorem branchCechRays_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

private theorem branchCechRays_subset_chart {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i :=
  fun a ha => mem_cechCommonRays.mp ha i hi

private abbrev branchCechInclusion (J : Finset MaximalChart) {i : MaximalChart} (hi : i ∈ J) :=
  toricFaceInclusion K (cechCommonFace J ⟨i, hi⟩)

private abbrev branchCechQuotient (b : Fin 4) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
  ChartRing K (cechCommonRays J) ⧸ toricSectionCechIdeal K (hBranchSection K b) J i hi

private abbrev branchCechProjection (b : Fin 4) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
  CommRingCat.ofHom (Ideal.Quotient.mk (toricSectionCechIdeal K (hBranchSection K b) J i hi))

/-- The actual branch pulled back to the given Čech face is its principal
section quotient, regardless of the containing frame chosen on that face. -/
def hBranchCechFaceChartIso (b : Fin 4) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    pullback (branchCechInclusion K J hi) (hBranchZeroInclusion K b) ≅
      Spec (CommRingCat.of (branchCechQuotient K b J i hi)) :=
  (hBranchZero_has_principalFaceChart K b i (cechCommonFace J ⟨i, hi⟩)
    (branchCechRays_subset_chart hi)).choose

theorem hBranchCechFaceChartIso_over (b : Fin 4) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    pullback.fst (branchCechInclusion K J hi) (hBranchZeroInclusion K b) =
      (hBranchCechFaceChartIso K b J i hi).hom ≫ Spec.map (branchCechProjection K b J i hi) :=
  (hBranchZero_has_principalFaceChart K b i (cechCommonFace J ⟨i, hi⟩)
    (branchCechRays_subset_chart hi)).choose_spec

/-- The geometric inclusion between the branch pullbacks to two Čech faces. -/
def hBranchCechFaceRestriction (b : Fin 4) {J T : Finset MaximalChart} (h : J ⊆ T)
    {i j : MaximalChart} (hi : i ∈ J) (hj : j ∈ T) :
    pullback (branchCechInclusion K T hj) (hBranchZeroInclusion K b) ⟶
      pullback (branchCechInclusion K J hi) (hBranchZeroInclusion K b) :=
  pullback.lift (pullback.fst _ _ ≫ faceMap K (branchCechRays_subset h)) (pullback.snd _ _) (by
    let fT := branchCechInclusion K T hj
    let fJ := branchCechInclusion K J hi
    let g := hBranchZeroInclusion K b
    let p := faceMap K (branchCechRays_subset h)
    have hp : p ≫ fJ = fT := fanFaceMap_comp_toricFaceInclusion K
      (s := cechCommonFace T ⟨j, hj⟩) (t := cechCommonFace J ⟨i, hi⟩) (branchCechRays_subset h)
    exact (Category.assoc (pullback.fst fT g) p fJ).trans
      ((congrArg (fun u => pullback.fst fT g ≫ u) hp).trans pullback.condition))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric restriction maps agree with the maps of the principal
quotient rings used in the branch Čech complex. -/
theorem hBranchCechFaceChartIso_restrict (b : Fin 4) {J T : Finset MaximalChart} (h : J ⊆ T)
    {i j : MaximalChart} (hi : i ∈ J) (hj : j ∈ T) :
    hBranchCechFaceRestriction K b h hi hj ≫ (hBranchCechFaceChartIso K b J i hi).hom =
      (hBranchCechFaceChartIso K b T j hj).hom ≫ Spec.map (CommRingCat.ofHom
        (toricSectionCechQuotientRes K (hBranchSection K b) h i j hi hj).toRingHom) := by
  let fJ := branchCechInclusion K J hi
  let fT := branchCechInclusion K T hj
  let g := hBranchZeroInclusion K b
  let eJ := hBranchCechFaceChartIso K b J i hi
  let eT := hBranchCechFaceChartIso K b T j hj
  let qJ := branchCechProjection K b J i hi
  let qT := branchCechProjection K b T j hj
  let p := CommRingCat.ofHom (toricSectionCechQuotientRes K (hBranchSection K b) h i j hi hj).toRingHom
  let r := CommRingCat.ofHom (restrictCechFace K h).toRingHom
  have heJ : pullback.fst fJ g = eJ.hom ≫ Spec.map qJ := hBranchCechFaceChartIso_over K b J i hi
  have heT : pullback.fst fT g = eT.hom ≫ Spec.map qT := hBranchCechFaceChartIso_over K b T j hj
  have hRing : qJ ≫ p = r ≫ qT := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact toricSectionCechQuotientRes_mk K (hBranchSection K b) h i j hi hj x
  letI : IsClosedImmersion (Spec.map qJ) := IsClosedImmersion.spec_of_surjective qJ Ideal.Quotient.mk_surjective
  apply (cancel_mono (Spec.map qJ)).mp
  change (hBranchCechFaceRestriction K b h hi hj ≫ eJ.hom) ≫ Spec.map qJ =
    (eT.hom ≫ Spec.map p) ≫ Spec.map qJ
  rw [Category.assoc, ← heJ, Category.assoc, ← Spec.map_comp, hRing, Spec.map_comp, ← Category.assoc, ← heT]
  exact pullback.lift_fst _ _ _

end

end Uniruledness.AbelianCover
