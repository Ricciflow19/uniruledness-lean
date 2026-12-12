import Uniruledness.AbelianCover.CanonicalCubeProjectionDensity
import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.HolomorphicLineMetricFromPartition

/-!
# A smooth positive reference metric on the canonical cube
-/

namespace Uniruledness.AbelianCover

open Set
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (I → ℂ) M] [IsManifold (𝓘(ℝ, I → ℂ)) ∞ M]

local notation "V" => I → ℂ

omit [DecidableEq I] in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic line cocycle on a compact smooth manifold has a
smooth positive Hermitian reference density in its atlas. -/
theorem exists_smoothHolomorphicLineReferenceDensity (g : M → M → V → ℂ)
    (hgAnalytic : ∀ i j, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source, AnalyticAt ℂ (g i j) x)
    (hgNonzero : ∀ i j, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source, g i j x ≠ 0)
    (hgComp : ∀ i j k x : M, x ∈ (chartAt V i).source → x ∈ (chartAt V j).source →
      x ∈ (chartAt V k).source →
        g i k (chartAt V i x) = g j k (chartAt V j x) * g i j (chartAt V i x)) :
    ∃ q : M → V → ℝ, (∀ i, ContDiffOn ℝ ∞ (q i) (chartAt V i).target) ∧
      (∀ i x, x ∈ (chartAt V i).target → 0 < q i x) ∧
      ∀ i j x, x ∈ (chartAt V i).source → x ∈ (chartAt V j).source →
        q i (chartAt V i x) = q j (chartAt V j x) * Complex.normSq (g i j (chartAt V i x)) := by
  classical
  let c (i : M) := chartAt V i
  have hCover : (univ : Set M) ⊆ ⋃ i : M, (c i).source :=
    fun y _ => mem_iUnion_of_mem y (mem_chart_source V y)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : M => (c i).source)
    (fun i => (c i).open_source) hCover
  have hCover' : (univ : Set M) ⊆ ⋃ i : t, (c i).source := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hy)
    obtain ⟨hit, hiy⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hiy
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, V)) isClosed_univ
    (fun i : t => (c i).source) (fun i => (c i).open_source) hCover'
  let p (i : t) := (w i : M → ℝ)
  have hpOne : ∀ x, ∑ j : t, p j x = 1 := by
    intro x
    simpa only [finsum_eq_sum_of_fintype, p] using w.sum_eq_one (mem_univ x)
  have hpSmooth (i : M) (j : t) : ContDiffOn ℝ ∞ (fun y => p j ((c i).symm y)) (c i).target := by
    have hInv : ContMDiffOn (𝓘(ℝ, V)) (𝓘(ℝ, V)) ∞ (c i).symm (c i).target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas i)
    exact contMDiffOn_iff_contDiffOn.mp ((w j).contMDiff.comp_contMDiffOn hInv)
  exact exists_hermitianLineDensity_of_partition c (fun i : t => (i : M)) p g
    w.nonneg hpOne hw hpSmooth hgAnalytic hgNonzero hgComp

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth positive densities on any natural tensor power of the
canonical line exist on a compact holomorphic atlas. -/
theorem exists_smoothCanonicalPowerReferenceDensity (r : ℕ)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      AnalyticAt ℂ ((chartAt V i).symm.trans (chartAt V j)) x) :
    ∃ q : M → V → ℝ, (∀ i, ContDiffOn ℝ ∞ (q i) (chartAt V i).target) ∧
      (∀ i x, x ∈ (chartAt V i).target → 0 < q i x) ∧
      ∀ i j x, x ∈ (chartAt V i).source → x ∈ (chartAt V j).source →
        q i (chartAt V i x) = q j (chartAt V j x) * Complex.normSq
          (((complexChartTransitionMatrix ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ r) := by
  classical
  let c (i : M) := chartAt V i
  let g (i j : M) (x : V) := ((complexChartTransitionMatrix ((c i).symm.trans (c j)) x).det⁻¹) ^ r
  have hDet (i j : M) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      (complexChartTransitionMatrix ((c i).symm.trans (c j)) x).det ≠ 0 := by
    let T := (c i).symm.trans (c j)
    exact complexChartTransitionMatrix_det_ne_zero T x hx (hTrans i j x hx).differentiableAt
      (hTrans j i (T x) (T.map_source hx)).differentiableAt
  have hgAnalytic (i j : M) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      AnalyticAt ℂ (g i j) x :=
    ((complexChartTransitionMatrix_det_analyticAt (hTrans i j x hx)).inv (hDet i j x hx)).pow r
  have hgNonzero (i j : M) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) : g i j x ≠ 0 :=
    pow_ne_zero r (inv_ne_zero (hDet i j x hx))
  have hSource (i j : M) (x : M) (hi : x ∈ (c i).source) (hj : x ∈ (c j).source) :
      c i x ∈ ((c i).symm.trans (c j)).source := by
    change c i x ∈ (c i).target ∧ (c i).symm (c i x) ∈ (c j).source
    rw [(c i).left_inv hi]
    exact ⟨(c i).map_source hi, hj⟩
  have hgComp (i j k x : M) (hi : x ∈ (c i).source) (hj : x ∈ (c j).source) (hk : x ∈ (c k).source) :
      g i k (c i x) = g j k (c j x) * g i j (c i x) := by
    unfold g
    rw [complexChartTransitionMatrix_det_cocycle (c i) (c j) (c k) hi hj
      (hTrans i j _ (hSource i j x hi hj)).differentiableAt
      (hTrans j k _ (hSource j k x hj hk)).differentiableAt, mul_inv_rev, mul_pow, mul_comm]
  exact exists_smoothHolomorphicLineReferenceDensity g hgAnalytic hgNonzero hgComp

/-- A smooth positive reference metric on the canonical cube. -/
theorem exists_smoothCanonicalCubeReferenceDensity
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      AnalyticAt ℂ ((chartAt V i).symm.trans (chartAt V j)) x) :
    ∃ q : M → V → ℝ, (∀ i, ContDiffOn ℝ ∞ (q i) (chartAt V i).target) ∧
      (∀ i x, x ∈ (chartAt V i).target → 0 < q i x) ∧
      ∀ i j x, x ∈ (chartAt V i).source → x ∈ (chartAt V j).source →
        q i (chartAt V i x) = q j (chartAt V j x) * Complex.normSq
          (((complexChartTransitionMatrix ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ 3) :=
  exists_smoothCanonicalPowerReferenceDensity 3 hTrans

end

end Uniruledness.AbelianCover
