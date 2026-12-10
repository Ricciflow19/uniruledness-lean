import Uniruledness.AbelianCover.ExplicitNormalizationFaceDeckAction
import Uniruledness.AbelianCover.ExplicitBranchFaceLogCotangent
import Uniruledness.AbelianCover.LogCotangentLocalization

/-!
# Localizing actual branch logarithmic modules in the common function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchLogBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance branchLogFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance branchLogFaceNonempty (s : FanFace) : Nonempty (faceScheme K s.val) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  infer_instance

local instance branchLogFaceDomain (s : FanFace) : IsDomain (ChartRing K s.val) :=
  chartRing_isDomain K s.val

private abbrev L := (toricScheme K).functionField

local instance branchLogGroundAlgebra : Algebra K (L K) := (hBranchGroundFieldMap K).toAlgebra

/-- The specified embedding of a toric face ring in the common function field. -/
noncomputable def branchLogFaceFieldMap (s : FanFace) : ChartRing K s.val →+* L K :=
  (@affineChartFunctionFieldMap (toricScheme K) (branchLogBaseIntegral K)
    (CommRingCat.of (ChartRing K s.val)) (toricFaceInclusion K s)
    (branchLogFaceImmersion K s) (branchLogFaceNonempty K s)).hom

abbrev branchLogFaceAlgebra (s : FanFace) : Algebra (ChartRing K s.val) (L K) :=
  (branchLogFaceFieldMap K s).toAlgebra

theorem branchLogFaceScalarTower (s : FanFace) :
    letI := branchLogFaceAlgebra K s
    IsScalarTower K (ChartRing K s.val) (L K) := by
  letI := branchLogFaceAlgebra K s
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change hBranchGroundFieldMap K x = branchLogFaceFieldMap K s (algebraMap K (ChartRing K s.val) x)
  exact (hBranchFaceFunctionFieldMap_constant K s x).symm

theorem branchLogFaceIsFractionRing (s : FanFace) :
    letI := branchLogFaceAlgebra K s
    IsFractionRing (ChartRing K s.val) (L K) :=
  @affineChartFunctionFieldMap_isFractionRing (toricScheme K) (branchLogBaseIntegral K)
    (CommRingCat.of (ChartRing K s.val)) (toricFaceInclusion K s)
    (branchLogFaceImmersion K s) (branchLogFaceNonempty K s)

variable [CharZero (toricScheme K).functionField]

def branchFaceEquations (s : FanFace) (i : MaximalChart) (hs : s.val ⊆ chartFacets i) (U : Finset (Fin 4)) :
    U → ChartRing K s.val := fun b => restrictChartRing K hs (hBranchChartSections K i b.val)

/-- The logarithmic differential module of the chosen branches, viewed
inside the rational cotangent module of the toric base. -/
def hBranchFaceLogModule (s : FanFace) (i : MaximalChart) (hs : s.val ⊆ chartFacets i) (U : Finset (Fin 4)) :
    letI := branchLogFaceAlgebra K s
    Submodule (ChartRing K s.val) Ω[L K⁄K] := by
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  exact equationLogCotangent K (ChartRing K s.val) (L K) (branchFaceEquations K s i hs U)

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extending the actual branch logarithmic module along a toric face
localization gives the same submodule as the restricted branch equations. -/
theorem hBranchFaceLogModule_localization (s t : FanFace) (h : t.val ⊆ s.val)
    (i : MaximalChart) (hs : s.val ⊆ chartFacets i) (U : Finset (Fin 4)) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceAlgebra K t
    Submodule.span (ChartRing K t.val) (hBranchFaceLogModule K s i hs U : Set Ω[L K⁄K]) =
      hBranchFaceLogModule K t i (h.trans hs) U := by
  let A := ChartRing K s.val
  let C := ChartRing K t.val
  letI : Algebra A C := (restrictChartRing K h).toRingHom.toAlgebra
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceAlgebra K t
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceScalarTower K t
  letI := branchLogFaceIsFractionRing K s
  letI := branchLogFaceIsFractionRing K t
  letI : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq (fun x => ((restrictChartRing K h).commutes x).symm)
  letI : IsScalarTower A C (L K) := IsScalarTower.of_algebraMap_eq (fun x => by
    change branchLogFaceFieldMap K s x = branchLogFaceFieldMap K t (restrictChartRing K h x)
    exact (RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K t s h) x).symm)
  letI : IsLocalization.Away (faceMonomial K hs t.val) C := faceIsLocalization K hs h
  let q := branchFaceEquations K s i hs U
  let q' := branchFaceEquations K t i (h.trans hs) U
  change Submodule.span C (equationLogCotangent K A (L K) q : Set Ω[L K⁄K]) = equationLogCotangent K C (L K) q'
  have he : algebraMap A C ∘ q = q' := by
    funext b
    exact (AlgHom.congr_fun (restrictChartRing_comp K hs h) (hBranchChartSections K i b.val)).symm
  exact (equationLogCotangent_localization K A C (L K) (Submonoid.powers (faceMonomial K hs t.val)) q).trans
    (congrArg (equationLogCotangent K C (L K)) he)

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the Cartier frame on a face preserves its logarithmic
differential submodule in the common function field. -/
theorem hBranchFaceLogModule_chart_eq (s : FanFace) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) (U : Finset (Fin 4)) :
    hBranchFaceLogModule K s i hi U = hBranchFaceLogModule K s j hj U := by
  let A := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let v := divisorTransition K (boundaryDivisor 5) hi hj
  let q := branchFaceEquations K s j hj U
  have hq : branchFaceEquations K s i hi U = fun b => (v : A) * q b := by
    funext b
    exact (congrFun (hBranchFaceSections_transition K i j s hi hj) b.val).symm
  change equationLogCotangent K A (L K) (branchFaceEquations K s i hi U) = equationLogCotangent K A (L K) q
  rw [hq]
  exact equationLogCotangent_scale K A (L K) q (fun b => hBranchOnFace_ne_zero K b.val j s hj) (fun _ => v)

set_option backward.isDefEq.respectTransparency false in
/-- The affine logarithmic modules restrict by inclusion inside the
common rational cotangent space, including when the containing chart changes. -/
def hBranchFaceLogRestriction (s t : FanFace) (h : t.val ⊆ s.val) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : t.val ⊆ chartFacets j) (U : Finset (Fin 4)) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceAlgebra K t
    letI := branchLogFaceScalarTower K s
    letI := branchLogFaceScalarTower K t
    (hBranchFaceLogModule K s i hi U).restrictScalars K →ₗ[K] (hBranchFaceLogModule K t j hj U).restrictScalars K := by
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceAlgebra K t
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceScalarTower K t
  have hIncl (x : Ω[L K⁄K]) (hx : x ∈ hBranchFaceLogModule K s i hi U) : x ∈ hBranchFaceLogModule K t j hj U := by
    rw [← hBranchFaceLogModule_chart_eq K t i j (h.trans hi) hj U,
      ← hBranchFaceLogModule_localization K s t h i hi U]
    exact Submodule.subset_span hx
  exact
    { toFun := fun x => ⟨x.val, hIncl x.val x.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }

end

end Uniruledness.AbelianCover
