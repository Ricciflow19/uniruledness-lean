import Uniruledness.AbelianCover.WallLaurentFunctionField
import Uniruledness.AbelianCover.ToricIntegralCurveDegrees

/-!
# Actual Cartier section degrees agree with the wall transition degree
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Uniruledness.AppendixA LaurentPolynomial

noncomputable section

universe u

variable (K : Type u) [Field K] (w : WallIndex)

local instance wallSectionDegreeIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance wallSectionDegreeProper : IsProper (wallStructureMap K w) := wallStructureMap_proper K w
local instance wallSectionDegreeNoetherian : IsNoetherian (wallCurve K w) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K w)
  letI := wallCurve_compactSpace K w
  exact AlgebraicGeometry.IsNoetherian.mk
local instance wallSectionDegreeChart (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e
local instance wallSectionDegreeLaurentChart : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance
local instance wallSectionDegreeOpenNonempty (e : Fin 2) : Nonempty (wallAffineCechOpen K w e) :=
  wallAffineCechOpen_nonempty K w e

private abbrev X := wallCurve K w
private abbrev U := wallAffineCechOpen K w
private abbrev W := ({0,1} : Finset (Fin 2)).inf (U K w)
private abbrev f := wallStructureMap K w

variable {M : (wallCurve K w).Modules}

/-- The actual Cartier equations of a nonzero wall section in its two
geometric affine frames. -/
def wallFramedSectionCartier (E : WallAffineFrames K M) (s : Γ(M,⊤)) (hs : s ≠ 0) :
    RationalCartierEquations (X K w) (Fin 2) :=
  framedGlobalSectionCartier (U K w) (wallAffineCechLineFrames K E)
    (wallAffineCechOpen_iSup K w) s hs

/-- The wall parameter has order minus one at the right endpoint. -/
theorem wallParameter_order_right_endpoint :
    Scheme.ord (wallRationalParameter K w : (X K w).functionField) (wallEndpoint K w 1) = -1 := by
  have hInv := wallAffineChart_coordinate_inv K w
  have hInv' : (wallRationalParameter K w : (X K w).functionField) =
      (affineChartFunctionFieldMap (wallAffineChart K w 1) Polynomial.X)⁻¹ := by
    change affineChartFunctionFieldMap (wallAffineChart K w 0) Polynomial.X = _
    rw [hInv,inv_inv]
  rw [hInv', Scheme.ord_inv]
  have h := affineChartFunctionFieldMap_order_eq_one (wallAffineChart K w 1)
    (wallChartOrigin K) Polynomial.X Polynomial.X_ne_zero rfl
  exact congrArg Neg.neg h

/-- The right endpoint is the pole of the left affine coordinate and
does not belong to the left affine chart. -/
theorem wallRightEndpoint_notMem_left : wallEndpoint K w 1 ∉ U K w 0 := by
  intro h
  obtain ⟨p,hp⟩ : ∃ p, wallAffineChart K w 0 p = wallEndpoint K w 1 := h
  have hOrd := affineChartFunctionFieldMap_order_nonneg (wallAffineChart K w 0) p Polynomial.X
    Polynomial.X_ne_zero
  change 0 ≤ Scheme.ord (wallRationalParameter K w : (X K w).functionField)
    (wallAffineChart K w 0 p) at hOrd
  rw [hp,wallParameter_order_right_endpoint] at hOrd
  omega

/-- The right endpoint is a closed point of the integral wall curve. -/
theorem wallRightEndpoint_isClosed : IsClosed ({wallEndpoint K w 1} : Set (X K w)) := by
  apply integralCurve_nonGeneric_isClosed (X K w) (wallCurve_coheight_le_one K w)
  intro h
  have hη : coheight (genericPoint (X K w)) = 0 := coheight_eq_zero.mpr
    (fun y _ => integralScheme_le_genericPoint (X K w) y)
  have hz := Scheme.ord_eq_zero_of_coheight_neq_one (hη ▸ zero_ne_one)
    (wallRationalParameter K w : (X K w).functionField)
  rw [← h,wallParameter_order_right_endpoint] at hz
  norm_num at hz

set_option maxRecDepth 5120 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero global wall section has the ordinary cycle degree
given by the Laurent transition of the geometric line frames. -/
theorem wallFramedSectionCartier_degree [CharZero K] [IsAlgClosed K]
    (E : WallAffineFrames K M) (s : Γ(M,⊤)) (hs : s ≠ 0) :
    AlgebraicCycle.degree (f K w) (wallFramedSectionCartier K w E s hs).toCycle =
      wallLineBundleDegree K E := by
  classical
  let D := wallFramedSectionCartier K w E s hs
  let a : (X K w).functionField := D.equation 0
  let b : (X K w).functionField := D.equation 1
  let t : (X K w).functionField := wallRationalParameter K w
  let ep := wallEndpoint K w 1
  let F := wallAffineCechLineFrames K E
  let u := (schemeLineFrameTransitions M (U K w) F K (f K w)).unit 0 1
  let cU := specStructureModuleIsoUnit ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0))
  obtain ⟨c,n,hc,hmon⟩ := laurentUnit_monomial K cU
  have hDeg : wallLineBundleDegree K E = n := by
    change orderAtChartOrigin K (cU : LaurentPolynomial K) = n
    rw [hmon,orderAtChartOrigin_C_mul_T K c hc n]
  have hval : wallLaurentSectionValue K w u.val = C c * T n := by
    have h := congrArg (fun v : (LaurentPolynomial K)ˣ => (v : LaurentPolynomial K))
      (wallAffineCechLineFrames_transition_value K E)
    exact h.trans hmon
  letI : Nonempty (W K w) := wallLaurentOverlap_nonempty K w
  have hW (i : Fin 2) : W K w ≤ U K w i := by
    apply Finset.inf_le
    fin_cases i <;> simp
  have hRatio : a / b = (X K w).germToFunctionField (W K w) u.val := by
    exact framedGlobalSectionCartier_equation_ratio_of_transition (U K w) F
      (wallAffineCechOpen_iSup K w) s hs 0 1 (W K w) (hW 0) (hW 1) u.val
      (schemeLineFrameTransitions_unit_smul M (U K w) F K (f K w) 0 1)
  rw [← wallLaurentSectionValue_functionField K w u.val,hval,map_mul,wallLaurent_functionField_T] at hRatio
  have hcf : affineChartFunctionFieldMap (wallLaurentCurveMap K w) (C c) ≠ 0 :=
    (((isUnit_iff_ne_zero.mpr hc).map C).map (affineChartFunctionFieldMap (wallLaurentCurveMap K w)).hom).ne_zero
  have hOrd (y : X K w) : Scheme.ord a y - Scheme.ord b y = n * Scheme.ord t y := by
    have h := congrArg (fun v : (X K w).functionField => Scheme.ord v y) hRatio
    rw [Scheme.ord_div y (D.equation 0).ne_zero (D.equation 1).ne_zero,
      Scheme.ord_mul hcf (zpow_ne_zero _ (wallRationalParameter K w).ne_zero),
      wallLaurent_functionField_C_order_zero K w c hc y, zero_add, Scheme.ord_zpow] at h
    exact h
  have hep : ep ∉ U K w 0 := wallRightEndpoint_notMem_left K w
  have hpoint (y : X K w) :
      D.toCycle y = Scheme.ord a y + (if y = ep then n else 0) := by
    by_cases hy : y ∈ U K w 0
    · have hn : y ≠ ep := fun h => hep (h ▸ hy)
      rw [D.toCycle_apply hy,if_neg hn,add_zero]
    · have hyR : y ∈ U K w 1 := by
        have h : y ∈ iSup (U K w) := by rw [wallAffineCechOpen_iSup K w]; trivial
        obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
        fin_cases i
        · exact (hy hi).elim
        · exact hi
      have hne : y ≠ wallEndpoint K w 0 := fun h =>
        hy (h ▸ ⟨wallChartOrigin K,rfl⟩)
      have ht := wallRationalParameter_divisor K w y
      change Scheme.ord t y = (if y = wallEndpoint K w 0 then 1 else 0) -
        (if y = ep then 1 else 0) at ht
      rw [if_neg hne,zero_sub] at ht
      have H := hOrd y
      rw [ht] at H
      rw [D.toCycle_apply hyR]
      change Scheme.ord b y = _
      by_cases he : y = ep <;> simp [he] at H ⊢ <;> omega
  let B : AlgebraicCycle (X K w) ℤ := Function.locallyFinsuppWithin.single ep n
  have hCycle : D.toCycle = rationalFunctionCycle a + B := by
    ext y
    change D.toCycle y = Scheme.ord a y + B y
    rw [hpoint,show B y = (if y = ep then n else 0) by simp [B,Function.locallyFinsuppWithin.single_apply,eq_comm]]
  change AlgebraicCycle.degree (f K w) D.toCycle = _
  rw [hCycle,map_add,properIntegralCurve_principal_degree_zero K (f K w)
      (wallCurve_coheight_le_one K w) a,zero_add,hDeg]
  have hRes : (f K w).residueDegree ep = 1 :=
    closedPoint_geometric_residueDegree_one K (f K w) ep (wallRightEndpoint_isClosed K w)
  simp [B,hRes]

end

end Uniruledness.AbelianCover
