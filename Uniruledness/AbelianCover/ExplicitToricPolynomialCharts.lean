import Uniruledness.AbelianCover.ExplicitToricKummerFiber

/-!
# Polynomial charts for the explicit toric Kummer model
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

noncomputable def hBranchPolynomialChart (i : MaximalChart) :
    Spec (CommRingCat.of (MvPolynomial (Fin 3) K)) ⟶ toricScheme K :=
  Spec.map (CommRingCat.ofHom (maximalChartRingEquiv K i).toRingHom) ≫ maximalChartInclusion K i

set_option backward.isDefEq.respectTransparency false in
instance hBranchPolynomialChart_isOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (hBranchPolynomialChart K i) := by
  let e : Spec (CommRingCat.of (MvPolynomial (Fin 3) K)) ≅ faceScheme K (chartFacets i) :=
    Scheme.Spec.mapIso (maximalChartRingEquiv K i).toRingEquiv.toCommRingCatIso.op
  let f : faceScheme K (chartFacets i) ⟶ toricScheme K := maximalChartInclusion K i
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  change IsOpenImmersion (e.hom ≫ f)
  exact IsOpenImmersion.comp e.hom f

set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialChart_comp (i : MaximalChart) :
    hBranchPolynomialChart K i ≫ toricStructureMap K =
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 3) K))) := by
  let g : Spec (CommRingCat.of (MvPolynomial (Fin 3) K)) ⟶ faceScheme K (chartFacets i) :=
    Spec.map (CommRingCat.ofHom (maximalChartRingEquiv K i).toRingHom)
  change (g ≫ maximalChartInclusion K i) ≫ toricStructureMap K = _
  rw [Category.assoc g, maximalChartInclusion_comp_structureMap]
  change Spec.map (CommRingCat.ofHom (maximalChartRingEquiv K i).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing K (chartFacets i)))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (maximalChartRingEquiv K i).commutes

noncomputable def hBranchPolynomialSection (i : MaximalChart) (b : Fin 4) :
    MvPolynomial (Fin 3) K :=
  maximalChartRingEquiv K i ((hBranchSection K b).onChart i)

set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialSection_functionField (i : MaximalChart) (b : Fin 4) :
    affineChartFunctionFieldMap (hBranchPolynomialChart K i) (hBranchPolynomialSection K i b) =
      hBranchFunctionFieldValue K i b := by
  let _ := maximalChartInclusion_isOpenImmersion K i
  let e := (maximalChartRingEquiv K i).toRingEquiv.toCommRingCatIso
  let _ : IsOpenImmersion (Spec.map e.hom) :=
    inferInstanceAs (IsOpenImmersion ((Scheme.Spec.mapIso e.op).hom))
  have h := affineChartFunctionFieldMap_restrict (maximalChartInclusion K i) e.hom
    (hBranchPolynomialChart K i) rfl
  exact congrArg (fun g : CommRingCat.of (ChartRing K (chartFacets i)) ⟶ (toricScheme K).functionField =>
    g ((hBranchSection K b).onChart i)) h

set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialCharts_cover (x : toricScheme K) :
    ∃ (i : MaximalChart) (p : Spec (CommRingCat.of (MvPolynomial (Fin 3) K))),
      hBranchPolynomialChart K i p = x := by
  let C := maximalChartCover K
  let i := C.idx x
  obtain ⟨y, hy⟩ := C.covers x
  let e := (maximalChartRingEquiv K i).toRingEquiv.toCommRingCatIso
  let z := Scheme.Spec.mapIso e.op
  refine ⟨i, z.inv y, ?_⟩
  have h : z.hom (z.inv y) = y :=
    congrArg (fun f : faceScheme K (chartFacets i) ⟶ faceScheme K (chartFacets i) => f y) z.inv_hom_id
  exact congrArg (maximalChartInclusion K i) h |>.trans hy

end Uniruledness.AbelianCover
