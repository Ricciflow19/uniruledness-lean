import Uniruledness.AbelianCover.NormalizationAnalyticCotangentProjectorFrame

/-!
# The regular cotangent projector on holomorphic sections
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

noncomputable section

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose.chart

namespace NormalizationCotangentProjectorData

variable {U : X.Opens} (D : NormalizationCotangentProjectorData U)
  (hU : AlgebraicGeometry.IsAffineOpen U)

local notation "U₀" => normalizationComplexOpen U
private abbrev Cot (W : Opens Z) := holomorphicCotangentSections c W
private abbrev Fun (W : Opens Z) := holomorphicFunctions c W

private theorem centered_mem {W : Opens Z} (q : W) :
    c q.val q.val ∈ cotangentChartDomain c W q.val := by
  have hq := (normalizationComplexPoint_has_analyticChart q.val).choose_spec
  refine ⟨(c q.val).map_source hq, ?_⟩
  change (c q.val).symm (c q.val q.val) ∈ W
  rw [(c q.val).left_inv hq]
  exact q.property

private def scalarValue {W : Opens Z} (_h : W ≤ U₀) (b : Cot W) (k : Fin D.m) (q : W) : ℂ :=
  D.inverse hU q.val (c q.val q.val)
    (b.val q.val ⟨c q.val q.val, centered_mem q⟩) k

set_option maxHeartbeats 9200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem scalarValue_eq_inChart {W : Opens Z} (h : W ≤ U₀) (b : Cot W) (k : Fin D.m)
    (i : Z) (x : V) (hx : x ∈ cotangentChartDomain c W i) :
    D.scalarValue hU h b k ⟨(c i).symm x, hx.2⟩ =
      D.inverse hU i x (b.val i ⟨x, hx⟩) k := by
  let q := (c i).symm x
  let y := c q q
  have hq := (normalizationComplexPoint_has_analyticChart q).choose_spec
  let xU : cotangentChartDomain c U₀ i :=
    ⟨x, cotangentChartDomain_mono c h i hx⟩
  have hInv := D.inverse_chartChange hU i q xU hq (b.val q ⟨y, centered_mem ⟨q, hx.2⟩⟩)
  have hb := holomorphicCotangentCoordinates_chartChange c W b i q x hx hq
  rw [holomorphicCotangentCoordinates_apply c W b i x hx,
    holomorphicCotangentCoordinates_apply c W b q y (centered_mem ⟨q, hx.2⟩)] at hb
  have he := congrFun hInv k
  change D.inverse hU i x
      ((b.val q ⟨y, centered_mem ⟨q, hx.2⟩⟩).comp (fderiv ℂ ((c i).symm.trans (c q)) x)) k =
    D.scalarValue hU h b k ⟨q, hx.2⟩ at he
  rw [← hb] at he
  exact he.symm

set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coefficients of a holomorphic cotangent section in the regular
projected frame are holomorphic scalar sections. -/
def toFunction {W : Opens Z} (h : W ≤ U₀) (k : Fin D.m) : Cot W →ₗ[ℂ] Fun W where
  toFun b := ⟨D.scalarValue hU h b k, by
    intro i x hx
    let g (y : V) := D.inverse hU i y (holomorphicCotangentCoordinates c W b i y) k
    have hI : DifferentiableWithinAt ℂ (D.inverse hU i) (cotangentChartDomain c W i) x :=
      (D.inverse_analyticAt hU i ⟨x, cotangentChartDomain_mono c h i hx⟩).differentiableAt.differentiableWithinAt
    have hb := holomorphicCotangentCoordinates_differentiableOn c W b i x hx
    let p : (Fin D.m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have hG : DifferentiableWithinAt ℂ g (cotangentChartDomain c W i) x :=
      p.differentiableAt.comp_differentiableWithinAt x (hI.clm_apply hb)
    have hEq (y : V) (hy : y ∈ cotangentChartDomain c W i) :
        holomorphicFunctionInChart c W (D.scalarValue hU h b k) i y = g y := by
      rw [holomorphicFunctionInChart_apply c _ i y hy, D.scalarValue_eq_inChart hU h b k i y hy]
      change _ = D.inverse hU i y (holomorphicCotangentCoordinates c W b i y) k
      rw [holomorphicCotangentCoordinates_apply c W b i y hy]
    exact hG.congr hEq (hEq x hx)⟩
  map_add' b d := by
    apply Subtype.ext
    funext q
    change D.inverse hU q.val (c q.val q.val) ((b + d).val q.val _) k =
      D.scalarValue hU h b k q + D.scalarValue hU h d k q
    simp only [scalarValue, Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' a b := by
    apply Subtype.ext
    funext q
    change D.inverse hU q.val (c q.val q.val) ((a • b).val q.val _) k = _
    simp only [scalarValue, Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply, Subalgebra.coe_smul]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiply a regular frame column by a holomorphic scalar section. -/
def fromFunction {W : Opens Z} (h : W ≤ U₀) (k : Fin D.m) : Fun W →ₗ[ℂ] Cot W where
  toFun b := holomorphicCotangentSection_smul c W (holomorphicFunctionInChart c W b.val)
    b.property (by
      intro i j x hx hj
      have hjx : c j ((c i).symm x) ∈ cotangentChartDomain c W j := by
        refine ⟨(c j).map_source hj, ?_⟩
        change (c j).symm (c j ((c i).symm x)) ∈ W
        rw [(c j).left_inv hj]
        exact hx.2
      rw [holomorphicFunctionInChart_apply c _ i x hx, holomorphicFunctionInChart_apply c _ j _ hjx]
      exact congrArg b.val (Subtype.ext ((c j).left_inv hj).symm))
    (holomorphicCotangentRestrict c h (D.column hU k))
  map_add' b d := by
    apply Subtype.ext
    funext i x
    let γ := (holomorphicCotangentRestrict c h (D.column hU k)).val i x
    change holomorphicFunctionInChart c W (b + d).val i x.val • γ =
      holomorphicFunctionInChart c W b.val i x.val • γ + holomorphicFunctionInChart c W d.val i x.val • γ
    rw [holomorphicFunctionInChart_apply c _ i x.val x.property]
    change (b.val ⟨(c i).symm x.val, x.property.2⟩ + d.val ⟨(c i).symm x.val, x.property.2⟩) • γ =
      holomorphicFunctionInChart c W b.val i x.val • γ + holomorphicFunctionInChart c W d.val i x.val • γ
    rw [holomorphicFunctionInChart_apply c _ i x.val x.property,
      holomorphicFunctionInChart_apply c _ i x.val x.property]
    exact add_smul _ _ γ
  map_smul' a b := by
    apply Subtype.ext
    funext i x
    let γ := (holomorphicCotangentRestrict c h (D.column hU k)).val i x
    change holomorphicFunctionInChart c W (a • b).val i x.val • γ =
      a • (holomorphicFunctionInChart c W b.val i x.val • γ)
    rw [holomorphicFunctionInChart_apply c _ i x.val x.property,
      holomorphicFunctionInChart_apply c _ i x.val x.property]
    exact mul_smul a (b.val ⟨(c i).symm x.val, x.property.2⟩) _

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toFunction_restrict {W W' : Opens Z} (h : W ≤ W') (h' : W' ≤ U₀)
    (k : Fin D.m) (b : Cot W') :
    D.toFunction hU (h.trans h') k (holomorphicCotangentRestrict c h b) =
      holomorphicFunctionsRestrict c h (D.toFunction hU h' k b) := by
  apply Subtype.ext
  funext q
  rfl

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fromFunction_restrict {W W' : Opens Z} (h : W ≤ W') (h' : W' ≤ U₀)
    (k : Fin D.m) (a : Fun W') :
    D.fromFunction hU (h.trans h') k (holomorphicFunctionsRestrict c h a) =
      holomorphicCotangentRestrict c h (D.fromFunction hU h' k a) := by
  apply Subtype.ext
  funext i x
  have hx := cotangentChartDomain_mono c h i x.property
  change holomorphicFunctionInChart c W (holomorphicFunctionsRestrict c h a).val i x.val • _ =
    holomorphicFunctionInChart c W' a.val i x.val • _
  rw [holomorphicFunctionInChart_apply c _ i x.val x.property, holomorphicFunctionInChart_apply c _ i x.val hx]
  rfl

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic cotangent identity is the sum of the scalar
coefficient maps followed by multiplication by their columns. -/
theorem sum_fromFunction_toFunction {W : Opens Z} (h : W ≤ U₀) (b : Cot W) :
    (∑ k, D.fromFunction hU h k (D.toFunction hU h k b)) = b := by
  let C := Cot W
  apply Subtype.ext
  funext i x
  let ev : C →ₗ[ℂ] (V →L[ℂ] ℂ) :=
    { toFun := fun s => s.val i x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (∑ k, D.fromFunction hU h k (D.toFunction hU h k b)) = ev b
  rw [map_sum]
  let xU : cotangentChartDomain c U₀ i := ⟨x.val, cotangentChartDomain_mono c h i x.property⟩
  let η := b.val i x
  have hh := DFunLike.congr_fun (D.inverse_spec hU i xU).1 η
  change D.frame hU i x.val (D.inverse hU i x.val η) = η at hh
  rw [frame, finiteColumnOperator_apply] at hh
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hh
  change holomorphicFunctionInChart c W (D.scalarValue hU h b k) i x.val • _ =
    D.inverse hU i x.val η k • holomorphicCotangentCoordinates c U₀ (D.column hU k) i x.val
  rw [holomorphicFunctionInChart_apply c _ i x.val x.property,
    D.scalarValue_eq_inChart hU h b k i x.val x.property,
    holomorphicCotangentCoordinates_apply c U₀ _ i x.val xU.property]
  rfl

end NormalizationCotangentProjectorData

end

end Uniruledness.AbelianCover
