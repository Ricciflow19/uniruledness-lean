import Uniruledness.AbelianCover.NormalizationAnalyticCharacterFrames
import Uniruledness.AbelianCover.NormalizationActiveBranchUnits

/-!
# Character frames differ from the active branch monomial by a base unit
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic character frame is locally the prescribed monomial
in the active radicals times a holomorphic nonvanishing function of
the base point. The formula uses any vertex containing the base point. -/
theorem NormalizationComplexAnalyticChart.vertexCharacterFrame_unit
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
    (hScale : MixedCubicEncodeEquivariant B A.encode) {x : V} (hx : x ∈ A.chart.target)
    (hBranch : ∀ j ∈ B, ∀ y, e y j = MvPolynomial.aeval y
      (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
    (hProj : ∀ᶠ v in 𝓝 x, e (A.decode v).1 = mixedCubicBaseCoordinates B v)
    (hEq : ∀ v ∈ A.chart.target,
      cubicChartSolution
        (fun z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)))
        (fun j z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
        (A.decode v))
    (hOff : ∀ j ∉ B, (A.decode x).2 j ≠ 0)
    (i : MaximalChart) (z : V)
    (hi : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i z)
    (a : CoverCharacter) :
    let p := (A.decode x).1
    let T := toricComplexVertexChart i ∘ toricComplexVertexMap A.baseIndex
    ∃ u : V → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, ∃ h : normalizationComplexProjection (A.chart.symm y) =
          toricComplexVertexMap i (T (A.decode y).1),
        normalizationVertexCharacterFrameValue i (T (A.decode y).1) (A.chart.symm y) h a =
          (∏ j ∈ B, y j ^ (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)) * u (A.decode y).1 := by
  classical
  let P (v : V) := (A.decode v).1
  let R (v : V) := (A.decode v).2
  let p := P x
  let T := toricComplexVertexChart i ∘ toricComplexVertexMap A.baseIndex
  let m (j : Fin 3) := (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)
  let D (v : V) := MvPolynomial.aeval v (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3))
  let N (j : Fin 3) (v : V) := MvPolynomial.aeval v (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc))
  let D' (v : V) := MvPolynomial.aeval (T v) (hBranchPolynomialSection ℂ i (A.radicalOrder 3))
  have hBase (y : V) (hy : y ∈ A.chart.target) :
      normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap A.baseIndex (P y) := by
    rw [A.base_coordinate y hy, normalizationChart_baseChart_eq_vertexMap]
  have hP : AnalyticAt ℂ P x := analyticAt_fst.comp (A.decode_analytic x hx)
  have hR : AnalyticAt ℂ R x := analyticAt_snd.comp (A.decode_analytic x hx)
  have hp : toricComplexVertexMap A.baseIndex p = toricComplexVertexMap i z := (hBase x hx).symm.trans hi
  have hz : T p = z := (congrArg (toricComplexVertexChart i) hp).trans
    (toricComplexVertexChart_apply_vertexMap i z)
  have hMain := (toricComplexVertexChart A.baseIndex).map_source
    (show toricComplexVertexMap A.baseIndex p ∈ (toricComplexVertexChart A.baseIndex).source from
      (toricComplexVertexChart_source A.baseIndex).symm ▸ mem_range_self p)
  rw [toricComplexVertexChart_apply_vertexMap] at hMain
  have hSub : p ∈ ((toricComplexVertexChart A.baseIndex).symm.trans (toricComplexVertexChart i)).source := by
    apply And.intro hMain
    change toricComplexVertexMap A.baseIndex p ∈ (toricComplexVertexChart i).source
    rw [hp, toricComplexVertexChart_source]
    exact mem_range_self z
  have hT : AnalyticAt ℂ T p := toricComplexVertexChart_transition_analyticAt _ _ _ hSub
  have hD : AnalyticAt ℂ D p := complexPolynomial_analyticAt _ _
  have hD₀ : D p ≠ 0 := (hEq x hx).1
  have hD' : AnalyticAt ℂ D' p := (complexPolynomial_analyticAt _ (T p)).comp hT
  have hD'₀ : D' p ≠ 0 := by
    change MvPolynomial.aeval (T p) (hBranchPolynomialSection ℂ i (A.radicalOrder 3)) ≠ 0
    rw [hz, (toricComplexBranchFrameChange_spec i A.baseIndex z p hp.symm).2.2]
    exact mul_ne_zero (toricComplexBranchFrameChange_spec i A.baseIndex z p hp.symm).2.1 hD₀
  have hInactive (j : Fin 3) (hj : j ∉ B) :
      ∃ ψ : V → ℂ, AnalyticAt ℂ ψ p ∧ ψ p ≠ 0 ∧
        ∀ᶠ y in 𝓝 x, R y j = ψ (P y) := by
    have hN : AnalyticAt ℂ (N j) p := complexPolynomial_analyticAt _ _
    obtain ⟨ψ, hψ, hψAna, _, hUni⟩ := exists_analyticCubicRoot (hN.div hD hD₀) (hOff j hj) ((hEq x hx).2 j)
    refine ⟨ψ, hψAna, hψ ▸ hOff j hj, ?_⟩
    have hJR : ContinuousAt (fun y => (P y, R y j)) x :=
      hP.continuousAt.prodMk ((continuous_apply j).continuousAt.comp hR.continuousAt)
    filter_upwards [hJR.eventually hUni, A.chart.open_target.eventually_mem hx] with y hy hy'
    exact hy.mp ((hEq y hy').2 j)
  have hFactors (j : Fin 3) : ∃ F : V → ℂ, AnalyticAt ℂ F p ∧ F p ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, R y j = (if j ∈ B then y j else 1) * F (P y) := by
    by_cases hj : j ∈ B
    · let u := mixedCubicEncodingFactor A.encode j
      obtain ⟨hu, _, hn⟩ := A.activeEncodingFactor_cubeAt B e hScale hx hBranch hProj hEq hj
      refine ⟨fun p' => (u p')⁻¹, hu.inv hn, inv_ne_zero hn, ?_⟩
      have huAt : ContinuousAt u (P x) := hu.continuousAt
      have hn' : ∀ᶠ y in 𝓝 x, u (P y) ≠ 0 :=
        (huAt.comp (f := P) hP.continuousAt).eventually (isOpen_compl_singleton.eventually_mem hn)
      filter_upwards [hn', A.chart.open_target.eventually_mem hx] with y hy₀ hy
      have h := congrFun (A.encode_decode y hy) j
      rw [mixedCubicEncodeEquivariant_active_eq hScale hj] at h
      simp only [hj, ite_true]
      change R y j = y j * (u (P y))⁻¹
      change R y j * u (P y) = y j at h
      rw [← h, mul_assoc, mul_inv_cancel₀ hy₀, mul_one]
    · obtain ⟨ψ, hψ, hψ₀, hEq⟩ := hInactive j hj
      exact ⟨ψ, hψ, hψ₀, hEq.mono (fun y hy => by simpa only [hj, ite_false, one_mul] using hy)⟩
  choose F hF hF₀ hFv using hFactors
  let u (v : V) := D' v ^ characterDegree a * ∏ j, F j v ^ m j
  have hu : AnalyticAt ℂ u p := (hD'.pow _).mul (Finset.univ.analyticAt_fun_prod (fun j _ => (hF j).pow _))
  have hu₀ : u p ≠ 0 := mul_ne_zero (pow_ne_zero _ hD'₀)
    (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hF₀ j)))
  refine ⟨u, hu, hu₀, ?_⟩
  have hTI : ∀ᶠ y in 𝓝 x, normalizationComplexProjection (A.chart.symm y) ∈ (toricComplexVertexChart i).source := by
    have hPr := normalizationComplexProjection_continuous.continuousAt.comp (A.chart.symm.continuousAt hx)
    exact hPr.eventually ((toricComplexVertexChart i).open_source.eventually_mem
      (by
        change normalizationComplexProjection (A.chart.symm x) ∈ (toricComplexVertexChart i).source
        rw [hi, toricComplexVertexChart_source]
        exact mem_range_self z))
  filter_upwards [eventually_all.mpr hFv, A.chart.open_target.eventually_mem hx, hTI] with y hy hyT hyI
  have hTy : normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i (T (P y)) := by
    have h := (toricComplexVertexChart i).left_inv hyI
    change toricComplexVertexMap i (toricComplexVertexChart i (normalizationComplexProjection (A.chart.symm y))) = _ at h
    rw [hBase y hyT] at h
    exact (hBase y hyT).trans h.symm
  refine ⟨hTy, ?_⟩
  rw [normalizationVertexCharacterFrameValue_mixedChart A i (T (P y)) y hyT hTy (hEq y hyT)]
  change D' (P y) ^ characterDegree a * (∏ j, R y j ^ m j) =
    (∏ j ∈ B, y j ^ m j) * u (P y)
  simp_rw [hy, mul_pow, Finset.prod_mul_distrib]
  have hProd : ∏ j, (if j ∈ B then y j else 1) ^ m j = ∏ j ∈ B, y j ^ m j := by
    rw [← Finset.prod_subset (Finset.subset_univ B) (fun j _ hj => by simp [hj])]
    exact Finset.prod_congr rfl (fun j hj => by simp [hj])
  rw [hProd]
  unfold u
  ring

end

end Uniruledness.AbelianCover
