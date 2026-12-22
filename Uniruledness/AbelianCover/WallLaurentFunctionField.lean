import Uniruledness.AbelianCover.WallFrameCartierTransitions
import Uniruledness.AbelianCover.ProperIntegralCurvePrincipalDegree
import Uniruledness.AppendixA.WallPrincipalDivisors

/-!
# Laurent coordinates and geometric orders on the wall function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Order Uniruledness.AppendixA LaurentPolynomial

noncomputable section

universe u

variable (K : Type u) [Field K] (w : WallIndex)

local instance wallLaurentFieldIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance wallLaurentFieldProper : IsProper (wallStructureMap K w) := wallStructureMap_proper K w
local instance wallLaurentFieldNoetherian : IsNoetherian (wallCurve K w) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K w)
  letI := wallCurve_compactSpace K w
  exact AlgebraicGeometry.IsNoetherian.mk
local instance wallLaurentFieldAffineImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e
local instance wallLaurentFieldLaurentImmersion : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

private abbrev U := wallAffineCechOpen K w
private abbrev W := ({0,1} : Finset (Fin 2)).inf (U K w)
private abbrev X := wallCurve K w

/-- Both wall charts are nonempty. -/
theorem wallAffineCechOpen_nonempty (e : Fin 2) : Nonempty (U K w e) :=
  ⟨⟨wallAffineChart K w e (wallChartOrigin K),⟨wallChartOrigin K,rfl⟩⟩⟩

/-- The two-chart intersection contains the Laurent chart. -/
theorem wallLaurentOverlap_nonempty : Nonempty (W K w) := by
  let q := wallLaurentCurveMap K w
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (LaurentPolynomial K))) := inferInstance
  have hp : q p ∈ q.opensRange := ⟨p,rfl⟩
  have hm : q p ∈ W K w := by
    change q p ∈ (({0,1} : Finset (Fin 2)).inf (U K w) : (X K w).Opens)
    rw [← wallLaurentCurveMap_opensRange_eq K w]
    exact hp
  exact ⟨⟨q p,hm⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a section in the Laurent coordinate and passing to the
function field is the section's original generic germ. -/
theorem wallLaurentSectionValue_functionField (a : Γ(X K w,W K w)) :
    letI : Nonempty (W K w) := wallLaurentOverlap_nonempty K w
    affineChartFunctionFieldMap (wallLaurentCurveMap K w) (wallLaurentSectionValue K w a) =
      (X K w).germToFunctionField (W K w) a := by
  let q := wallLaurentCurveMap K w
  let V := q ''ᵁ (⊤ : (Spec (CommRingCat.of (LaurentPolynomial K))).Opens)
  let hV : V = W K w := q.image_top_eq_opensRange.trans (wallLaurentCurveMap_opensRange_eq K w)
  letI : Nonempty (W K w) := wallLaurentOverlap_nonempty K w
  letI : Nonempty V := hV.symm ▸ wallLaurentOverlap_nonempty K w
  let b := (X K w).presheaf.map (homOfLE hV.le).op a
  let E := affineChartCoordinates q
  have hEval : E.inv b = wallLaurentSectionValue K w a := by
    rw [wallLaurentSectionValue_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).hom
      ((q.appIso ⊤).hom b) = _
    congr 1
    change (q.appIso ⊤).hom ((X K w).presheaf.map (homOfLE hV.le).op a) = _
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  change (X K w).germToFunctionField V (E.hom (wallLaurentSectionValue K w a)) =
    (X K w).germToFunctionField (W K w) a
  rw [← hEval,E.inv_hom_id_apply]
  have hη : genericPoint (X K w) ∈ V :=
    ((genericPoint_spec (X K w)).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  exact ConcreteCategory.congr_hom ((X K w).presheaf.germ_res (homOfLE hV.le) (genericPoint (X K w)) hη) a

set_option backward.isDefEq.respectTransparency false in
private theorem wallLaurent_functionField_restrict (e : Fin 2) (a : Polynomial K) :
    affineChartFunctionFieldMap (wallLaurentCurveMap K w) (wallLaurentProjectionRingHom K e a) =
      affineChartFunctionFieldMap (wallAffineChart K w e) a := by
  let p := wallLaurentProjectionRingHom K e
  let q := wallLaurentCurveMap K w
  let f := wallAffineChart K w e
  have h : Spec.map p ≫ f = q := by
    rw [← wallLaurentProjection_eq_specMap K e, wallLaurentProjection_comp_affineChart]
  letI : IsOpenImmersion (Spec.map p ≫ f) := h.symm ▸ inferInstanceAs (IsOpenImmersion q)
  letI : IsOpenImmersion (Spec.map p) := IsOpenImmersion.of_comp (Spec.map p) f
  exact ConcreteCategory.congr_hom (affineChartFunctionFieldMap_restrict f p q h) a

/-- The Laurent monomial of exponent one represents the wall parameter. -/
theorem wallLaurent_functionField_T_one :
    affineChartFunctionFieldMap (wallLaurentCurveMap K w) (T 1) =
      (wallRationalParameter K w : (X K w).functionField) := by
  have h : wallLaurentProjectionRingHom K 0 Polynomial.X = T 1 := Polynomial.toLaurent_X
  rw [← h]
  exact wallLaurent_functionField_restrict K w 0 Polynomial.X

/-- Laurent monomials become integral powers of the actual parameter. -/
theorem wallLaurent_functionField_T (n : ℤ) :
    affineChartFunctionFieldMap (wallLaurentCurveMap K w) (T n) =
      (wallRationalParameter K w : (X K w).functionField) ^ n := by
  let q := wallLaurentCurveMap K w
  let m := (Units.map (affineChartFunctionFieldMap q).hom.toMonoidHom).comp (laurentAxisUnits K)
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hz : m z = wallRationalParameter K w := Units.ext (wallLaurent_functionField_T_one K w)
  have hn : Multiplicative.ofAdd n = z ^ n := by
    change n = n • (1 : ℤ)
    simp
  have h : m (Multiplicative.ofAdd n) = (wallRationalParameter K w) ^ n := by
    rw [hn,map_zpow,hz]
  exact (congrArg Units.val h).trans (Units.val_zpow_eq_zpow_val _ _)

/-- A nonzero Laurent constant has order zero everywhere on the wall. -/
theorem wallLaurent_functionField_C_order_zero (c : K) (hc : c ≠ 0) (y : X K w) :
    Scheme.ord (affineChartFunctionFieldMap (wallLaurentCurveMap K w) (C c)) y = 0 := by
  obtain ⟨e,p,rfl⟩ := wallAffineCharts_jointlySurjective K w y
  have hC : wallLaurentProjectionRingHom K e (Polynomial.C c) = C c := by
    fin_cases e
    · exact Polynomial.toLaurent_C c
    · change invert (Polynomial.toLaurent (Polynomial.C c)) = _
      rw [Polynomial.toLaurent_C,invert_C]
  rw [← hC,wallLaurent_functionField_restrict]
  apply affineChartFunctionFieldMap_order_eq_zero
  intro h
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    ((isUnit_iff_ne_zero.mpr hc).map Polynomial.C))

end

end Uniruledness.AbelianCover
