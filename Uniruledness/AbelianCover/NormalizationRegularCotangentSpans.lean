import Uniruledness.AbelianCover.CoordinateJacobianSpan
import Uniruledness.AbelianCover.NormalizationComplexAffineRegularCharts
import Uniruledness.AbelianCover.NormalizationRegularCotangentFiber

/-!
# Regular differentials span the ordinary analytic cotangent fibers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter KaehlerDifferential Opposite Set
  TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ
local instance : IsIntegral (toricKummerCover ℂ (hBranchRatio ℂ)) :=
  toricKummerCover_isIntegral ℂ (hBranchRatio ℂ)

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose.chart
private abbrev ground := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev groundAlgebra (U : X.Opens) : Algebra ℂ Γ(X, U) :=
  (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic cotangent fiber of any affine normalization open is
spanned by the evaluations of its actual regular differentials. -/
theorem normalizationRegularCotangentEvaluation_surjective
    {U : X.Opens} (hU : IsAffineOpen U) (i : Z)
    (x : cotangentChartDomain c (normalizationComplexOpen U) i) :
    Function.Surjective (normalizationRegularCotangentEvaluation hU i x) := by
  classical
  let q := (c i).symm x.val
  obtain ⟨A, R, j, ev, hAq, hj, hEval, _, base, root, hCoords⟩ :=
    normalizationComplexPoint_has_affineRegularChart_and_coordinates q
  letI : IsOpenImmersion j := hj
  let C := (normalizationComplexPoint_has_analyticChart i).choose
  let t := C.chart.symm.trans A.chart
  let t' := A.chart.symm.trans C.chart
  let w := t x.val
  have hx : x.val ∈ t.source := ⟨x.property.1, hAq⟩
  have hw : w ∈ A.chart.target := A.chart.map_source hAq
  have hwq : A.chart.symm w = q := A.chart.left_inv hAq
  let J := j ''ᵁ (⊤ : (Spec R).Opens)
  have hJ : IsAffineOpen J := by
    rw [show J = j.opensRange from j.image_top_eq_opensRange]
    exact isAffineOpen_opensRange j
  have hSupport (y : V) (hy : y ∈ A.chart.target) :
      normalizationComplexPointSupport (A.chart.symm y) ∈ J := by
    change normalizationComplexPointSupport (A.chart.symm y) ∈ (J : Set X)
    rw [show J = j.opensRange from j.image_top_eq_opensRange, Scheme.Hom.coe_opensRange]
    let s := IsLocalRing.closedPoint ℂ
    refine ⟨Spec.map (CommRingCat.ofHom (ev y)) s, ?_⟩
    exact (congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ X => g s) (hEval y hy)).symm
  have hqJ : normalizationComplexPointSupport q ∈ J := hwq ▸ hSupport w hw
  obtain ⟨r, hr, hxR⟩ := hU.exists_basicOpen_le ⟨normalizationComplexPointSupport q, hqJ⟩ x.property.2
  let W := X.basicOpen r
  let hW := hU.basicOpen r
  letI := groundAlgebra W
  letI := groundAlgebra U
  let xW : cotangentChartDomain c (normalizationComplexOpen W) i := ⟨x.val, x.property.1, hxR⟩
  let eW := normalizationRegularCotangentEvaluation hW i xW
  have hRange : eW.range ≤ (normalizationRegularCotangentEvaluation hU i x).range :=
    normalizationRegularCotangentEvaluation_range_basicOpen hU i r xW
  apply LinearMap.range_eq_top.mp
  apply top_unique
  refine le_trans ?_ hRange
  apply Eq.ge
  let D := A.decode ∘ t
  let E := t' ∘ A.encode
  have ht : AnalyticAt ℂ t x.val := C.transition_analyticAt A x.val x.property.1 hAq
  have ht' : AnalyticAt ℂ t' w := by
    apply A.transition_analyticAt C w hw
    rw [hwq]
    exact C.chart.map_target x.property.1
  have hD : DifferentiableAt ℂ D x.val := ((A.decode_analytic w hw).comp (f := t) ht).differentiableAt
  have hE : DifferentiableAt ℂ E (D x.val) := by
    have hh : AnalyticAt ℂ t' (A.encode (A.decode w)) := by rw [A.encode_decode w hw]; exact ht'
    exact (hh.comp (f := A.encode) (A.encode_analytic w hw)).differentiableAt
  have hNear : ∀ᶠ y in 𝓝 x.val, y ∈ t.source ∧ (c i).symm y ∈ normalizationComplexOpen W := by
    filter_upwards [t.open_source.eventually_mem hx,
      ((c i).symm.continuousAt x.property.1).eventually
        ((normalizationComplexOpen W).isOpen.eventually_mem hxR)] with y hy hyW
    exact ⟨hy, hyW⟩
  have hInv : E ∘ D =ᶠ[𝓝 x.val] id := by
    filter_upwards [hNear] with y hy
    have hT : t y ∈ A.chart.target := A.chart.map_source hy.1.2
    have hY : A.chart.symm (t y) = C.chart.symm y := A.chart.left_inv hy.1.2
    change C.chart (A.chart.symm (A.encode (A.decode (t y)))) = y
    rw [A.encode_decode (t y) hT, hY, C.chart.right_inv hy.1.1]
  have hValue (y : V) (hy : y ∈ A.chart.target) (a : R) :
      normalizationAffineOpenEvaluation hJ (A.chart.symm y) (hSupport y hy) ((affineChartCoordinates j).hom a) =
        ev y a := by
    let f := normalizationAffineOpenEvaluation hJ (A.chart.symm y) (hSupport y hy)
    have hSpec := normalizationAffineOpenEvaluation_spec hJ (A.chart.symm y) (hSupport y hy)
    rw [← affineChartCoordinates_fromSpec j hJ, ← Spec.map_comp_assoc, hEval y hy] at hSpec
    exact ConcreteCategory.congr_hom (Spec.map_injective ((cancel_mono j).mp hSpec)) a
  have hMem (a : R) : fderiv ℂ (fun y => ev (t y) a) x.val ∈ eW.range := by
    let b := (X.presheaf.map (homOfLE hr).op) ((affineChartCoordinates j).hom a)
    have hEq : normalizationAffineSectionValue hW b ∘ (c i).symm =ᶠ[𝓝 x.val]
        (fun y => ev (t y) a) := by
      filter_upwards [hNear] with y hy
      have hT : t y ∈ A.chart.target := A.chart.map_source hy.1.2
      have hY : A.chart.symm (t y) = (c i).symm y := A.chart.left_inv hy.1.2
      have hyW : normalizationComplexPointSupport ((c i).symm y) ∈ W := hy.2
      change normalizationAffineSectionValue hW b ((c i).symm y) = _
      rw [normalizationAffineSectionValue, dite_eq_left hyW]
      exact (normalizationAffineOpenEvaluation_restrict hJ hW hr ((c i).symm y) hyW
        ((affineChartCoordinates j).hom a)).trans (by
          let evJ (z : normalizationComplexOpen J) :=
            normalizationAffineOpenEvaluation hJ z.val z.property ((affineChartCoordinates j).hom a)
          have he : (⟨A.chart.symm (t y), hSupport (t y) hT⟩ : normalizationComplexOpen J) =
              ⟨(c i).symm y, hr hyW⟩ := Subtype.ext hY
          exact (congrArg evJ he).symm.trans (hValue (t y) hT a))
    refine ⟨KaehlerDifferential.D ℂ Γ(X, W) b, ?_⟩
    change normalizationRegularCotangentEvaluation hW i xW (KaehlerDifferential.D ℂ Γ(X, W) b) = _
    rw [normalizationRegularCotangentEvaluation_D]
    exact hEq.fderiv_eq
  apply coordinateDifferentials_span_of_eventually_leftInverse hD hE hInv eW.range
  · intro k
    have he : (fun y => (D y).1 k) = fun y => ev (t y) (base k) :=
      funext fun y => (congrFun (hCoords (t y)).1 k).symm
    rw [he]
    exact hMem (base k)
  · intro k
    have he : (fun y => (D y).2 k) = fun y => ev (t y) (root k) :=
      funext fun y => (congrFun (hCoords (t y)).2 k).symm
    rw [he]
    exact hMem (root k)

end

end Uniruledness.AbelianCover
