import Uniruledness.AbelianCover.AtlasDeRhamMixedCurvaturePairing
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization

/-!
# Vanishing of the triple pairing when line sections have no common zero
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
  {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
  {g : Fin 3 → I → I → E → ℂ}

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
omit [Fintype I] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E] in
/-- Three sections with no common zero admit curvature representatives
whose pointwise triple wedge vanishes. -/
theorem chartHermitianLineMetric_triple_sections_localize
    (m : ∀ a, ChartHermitianLineMetric c (g a)) (s : ∀ a, ChartHolomorphicLineSection c (g a))
    (k : M → I) (hk : ∀ q, q ∈ (c (k q)).source)
    (hNoCommon : ∀ q, ∃ a : Fin 3, (s a).coefficient (k q) (c (k q) q) ≠ 0) :
    ∃ (n : ∀ a, ChartHermitianLineMetric c (g a)), ∀ i x, x ∈ (c i).target →
      ∃ a : Fin 3, hermitianLineCurvature ((n a).density i) x = 0 := by
  let S (q : M) : ℝ := ∑ a : Fin 3, lineSectionNormSq (m a) (s a) k q
  have hS : Continuous S := continuous_finsetSum _ fun a _ => lineSectionNormSq_continuous (m a) (s a) k hk
  have hNonneg (q : M) (a : Fin 3) : 0 ≤ lineSectionNormSq (m a) (s a) k q :=
    mul_nonneg ((m a).positive (k q) _ ((c (k q)).map_source (hk q))).le (Complex.normSq_nonneg _)
  have hPos (q : M) : 0 < S q := by
    obtain ⟨a, ha⟩ := hNoCommon q
    have hNorm : 0 < lineSectionNormSq (m a) (s a) k q :=
      mul_pos ((m a).positive (k q) _ ((c (k q)).map_source (hk q))) (Complex.normSq_pos.mpr ha)
    exact hNorm.trans_le (Finset.single_le_sum (fun a _ => hNonneg q a) (Finset.mem_univ a))
  obtain ⟨q₀, _, hMin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (Set.univ : Set M).Nonempty) hS.continuousOn
  let δ := S q₀ / 4
  have hδ : 0 < δ := div_pos (hPos q₀) (by norm_num)
  refine ⟨fun a => (m a).localizeAtSection (s a) δ hδ, fun i x hx => ?_⟩
  let q := (c i).symm x
  have hLarge : ∃ a : Fin 3, δ < lineSectionNormSq (m a) (s a) k q := by
    by_contra! h
    have hBound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun a _ => h a)
    change S q ≤ ∑ _a : Fin 3, δ at hBound
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hBound
    have hMin' : S q₀ ≤ S q := hMin (mem_univ q)
    change S q ≤ (3 : ℝ) * (S q₀ / 4) at hBound
    linarith only [hBound, hMin', hPos q₀]
  obtain ⟨a, ha⟩ := hLarge
  have hEq := chartLineSectionNormSq_transition (m a) (s a) i (k q) q ((c i).map_target hx) (hk q)
  rw [show c i q = x from (c i).right_inv hx] at hEq
  exact ⟨a, chartHermitianLineMetric_localized_curvature_zero (m a) (s a) hδ i x hx (hEq.symm ▸ ha)⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 3300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature classes of three lines with no common section zero
have zero integrated triple pairing. -/
theorem atlasDeRhamTwoMixedCurvaturePairing_eq_zero_of_no_common_section_zero
    (basis : Module.Basis (Fin 6) ℝ E) (p : I → M → ℝ) {μ : Measure E} [IsAddHaarMeasure μ]
    (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ a i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ (g a i j) x)
    (hg₀ : ∀ a i j x, x ∈ ((c i).symm.trans (c j)).source → g a i j x ≠ 0)
    (m : ∀ a, ChartHermitianLineMetric c (g a)) (s : ∀ a, ChartHolomorphicLineSection c (g a))
    (k : M → I) (hk : ∀ q, q ∈ (c (k q)).source)
    (hNoCommon : ∀ q, ∃ a : Fin 3, (s a).coefficient (k q) (c (k q) q) ≠ 0) :
    let C (a : Fin 3) : AtlasDeRhamTwo c A := Submodule.Quotient.mk
      (chartHermitianLineMetricCurvature c A (g a) hT hA (hg a) (hg₀ a) (m a))
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) basis c A p hpOne hpSupp hpSmooth
      (fun i j x hx => (hT i j x hx).contDiffAt) hA (C 0) (C 1) (C 2) = 0 := by
  obtain ⟨n, hn⟩ := chartHermitianLineMetric_triple_sections_localize m s k hk hNoCommon
  let C (a : Fin 3) : AtlasDeRhamTwo c A := Submodule.Quotient.mk
    (chartHermitianLineMetricCurvature c A (g a) hT hA (hg a) (hg₀ a) (m a))
  let D (a : Fin 3) := chartHermitianLineMetricCurvature c A (g a) hT hA (hg a) (hg₀ a) (n a)
  have hClasses (a : Fin 3) : C a = Submodule.Quotient.mk (D a) :=
    chartHermitianLineMetric_curvatureClass_eq c A (g a) hT hA (hg a) (hg₀ a) (m a) (n a)
  change atlasDeRhamTwoMixedCurvaturePairing (μ := μ) basis c A p hpOne hpSupp hpSmooth
      (fun i j x hx => (hT i j x hx).contDiffAt) hA (C 0) (C 1) (C 2) = 0
  rw [hClasses 0, hClasses 1, hClasses 2, atlasDeRhamTwoMixedCurvaturePairing_mk]
  unfold atlasMixedCurvatureIntegral
  apply Finset.sum_eq_zero
  intro i _
  rw [← integral_zero]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  obtain ⟨a, hZ⟩ := hn i x hx
  have hZero : (D a).val i x = 0 := hZ
  change p i ((c i).symm x) * coordinateWedgeTwo ((D 0).val i x)
    (coordinateWedgeTwo ((D 1).val i x) (coordinateWedgeTwo ((D 2).val i x) (constOfIsEmpty ℝ E (Fin 0) 1))) basis = 0
  fin_cases a
  · rw [show (D 0).val i x = 0 from hZero]
    change p i ((c i).symm x) * coordinateWedgeTwoLinearLeft _ 0 basis = 0
    rw [_root_.map_zero]
    simp
  · rw [show (D 1).val i x = 0 from hZero]
    change p i ((c i).symm x) * coordinateWedgeTwoLinearRight _ (coordinateWedgeTwoLinearLeft _ 0) basis = 0
    rw [_root_.map_zero, _root_.map_zero]
    simp
  · rw [show (D 2).val i x = 0 from hZero]
    change p i ((c i).symm x) * coordinateWedgeTwoLinearRight _
      (coordinateWedgeTwoLinearRight _ (coordinateWedgeTwoLinearLeft _ 0)) basis = 0
    rw [_root_.map_zero, _root_.map_zero, _root_.map_zero]
    simp

end

end Uniruledness.AbelianCover
