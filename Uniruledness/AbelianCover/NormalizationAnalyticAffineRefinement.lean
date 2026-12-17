import Uniruledness.AbelianCover.NormalizationComplexZariskiOpens

/-!
# A finite analytic refinement of a scheme cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

local instance analyticRefinementIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance analyticRefinementCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

/-- Restrict a normalization chart to the complex points of an algebraic open. -/
def NormalizationComplexAnalyticChart.restrictToAlgebraicOpen
    (A : NormalizationComplexAnalyticChart) (U : Z.Opens) : NormalizationComplexAnalyticChart := by
  let W := normalizationComplexPointSupport ⁻¹' (U : Set Z)
  let c := A.chart.restrOpen W (normalizationComplexPointSupport_isOpen_preimage U)
  have hTarget : c.target ⊆ A.chart.target := inter_subset_left
  exact { A with
    chart := c
    decode_analytic := fun v hv => A.decode_analytic v (hTarget hv)
    encode_analytic := fun v hv => A.encode_analytic v (hTarget hv)
    encode_decode := fun v hv => A.encode_decode v (hTarget hv)
    base_coordinate := fun v hv => A.base_coordinate v (hTarget hv)
    radical_coordinate := fun v hv => A.radical_coordinate v (hTarget hv) }

theorem NormalizationComplexAnalyticChart.restrictToAlgebraicOpen_source
    (A : NormalizationComplexAnalyticChart) (U : Z.Opens) :
    (A.restrictToAlgebraicOpen U).chart.source =
      A.chart.source ∩ normalizationComplexPointSupport ⁻¹' (U : Set Z) :=
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A scheme-open cover of the normalization admits a finite analytic
refinement subordinate to the complex points of its opens. -/
theorem normalizationComplexPoint_finiteAnalyticRefinement
    {I : Type*} (U : I → Z.Opens) (hU : iSup U = ⊤) :
    ∃ (t : Finset M) (A : t → NormalizationComplexAnalyticChart) (k : t → I),
      (∀ q : M, ∃ j : t, q ∈ (A j).chart.source) ∧
      ∀ (j : t) (q : M), q ∈ (A j).chart.source → normalizationComplexPointSupport q ∈ U (k j) := by
  classical
  have hCover (q : M) : ∃ i, normalizationComplexPointSupport q ∈ U i := by
    apply Opens.mem_iSup.mp
    rw [hU]
    trivial
  let k' := fun q => (hCover q).choose
  let A' (q : M) := ((normalizationComplexPoint_has_analyticChart q).choose).restrictToAlgebraicOpen (U (k' q))
  have hQ (q : M) : q ∈ (A' q).chart.source :=
    ⟨(normalizationComplexPoint_has_analyticChart q).choose_spec, (hCover q).choose_spec⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q : M => (A' q).chart.source)
    (fun q => (A' q).chart.open_source) (fun q _ => mem_iUnion_of_mem q (hQ q))
  refine ⟨t, fun q => A' q.val, fun q => k' q.val, ?_, fun _ _ h => h.2⟩
  intro q
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht (mem_univ q))
  obtain ⟨hjt, hq⟩ := mem_iUnion.mp hj
  exact ⟨⟨j, hjt⟩, hq⟩

end

end Uniruledness.AbelianCover
