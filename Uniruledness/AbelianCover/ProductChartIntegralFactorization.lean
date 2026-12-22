import Uniruledness.AbelianCover.ProductHolomorphicAtlas
import Uniruledness.AbelianCover.HermitianCurvaturePairing
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product partitions and factorization of chart integrals
-/

namespace Uniruledness.AbelianCover

open Set MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype I] [Fintype J]

/-- Multiply two subordinate chart weights on the product. -/
def productChartWeight (p : I → M → ℝ) (q : J → N → ℝ) (i : I × J) (z : M × N) : ℝ :=
  p i.1 z.1 * q i.2 z.2

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem productChartWeight_sum_one (p : I → M → ℝ) (q : J → N → ℝ)
    (hp : ∀ x, ∑ i, p i x = 1) (hq : ∀ y, ∑ j, q j y = 1) (z : M × N) :
    ∑ i, productChartWeight p q i z = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [productChartWeight, ← Finset.mul_sum, hq, mul_one, hp]

variable (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph N F)
  (p : I → M → ℝ) (q : J → N → ℝ)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Fintype I] [Fintype J] in
theorem productChartWeight_support
    (hp : ∀ i, tsupport (p i) ⊆ (c i).source) (hq : ∀ j, tsupport (q j) ⊆ (d j).source)
    (i : I × J) : tsupport (productChartWeight p q i) ⊆ (holomorphicProductCharts c d i).source := by
  intro z hz
  exact ⟨hp i.1 (tsupport_comp_subset_preimage (p i.1) continuous_fst (tsupport_mul_subset_left hz)),
    hq i.2 (tsupport_comp_subset_preimage (q i.2) continuous_snd (tsupport_mul_subset_right hz))⟩

omit [Fintype I] [Fintype J] in
theorem productChartWeight_contDiffOn {r : ℕ∞ω}
    (hp : ∀ i j, ContDiffOn ℝ r (fun x => p j ((c i).symm x)) (c i).target)
    (hq : ∀ i j, ContDiffOn ℝ r (fun y => q j ((d i).symm y)) (d i).target)
    (i j : I × J) :
    ContDiffOn ℝ r (fun x => productChartWeight p q j ((holomorphicProductCharts c d i).symm x))
      (holomorphicProductCharts c d i).target := by
  let s := (holomorphicProductCharts c d i).target
  have hf : MapsTo Prod.fst s (c i.1).target := fun _ hx => hx.1
  have hg : MapsTo Prod.snd s (d i.2).target := fun _ hx => hx.2
  exact ((hp i.1 j.1).comp contDiff_fst.contDiffOn hf).mul
    ((hq i.2 j.2).comp contDiff_snd.contDiffOn hg)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [BorelSpace E] [BorelSpace F] in
/-- Integration of a separated coordinate density on a product finite
atlas is the product of the integrals of its two factors. -/
theorem productChartIntegral_factorization (f : I → E → ℝ) (g : J → F → ℝ) :
    (∑ ij, ∫ z in (holomorphicProductCharts c d ij).target,
      productChartWeight p q ij ((holomorphicProductCharts c d ij).symm z) *
        (f ij.1 z.1 * g ij.2 z.2) ∂(μ.prod ν)) =
      (∑ i, ∫ x in (c i).target, p i ((c i).symm x) * f i x ∂μ) *
        (∑ j, ∫ y in (d j).target, q j ((d j).symm y) * g j y ∂ν) := by
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ z in (c i).target ×ˢ (d j).target,
    (p i ((c i).symm z.1) * q j ((d j).symm z.2)) * (f i z.1 * g j z.2) ∂(μ.prod ν)) = _
  simpa only [mul_mul_mul_comm] using setIntegral_prod_mul (μ := μ) (ν := ν)
    (fun x => p i ((c i).symm x) * f i x) (fun y => q j ((d j).symm y) * g j y)
    (c i).target (d j).target

variable [CompactSpace N] [Nonempty N] [MeasureTheory.Measure.IsAddHaarMeasure ν]

set_option backward.isDefEq.respectTransparency false in
/-- A positive continuous coordinate density integrates to a positive
number against a finite nonnegative subordinate partition. -/
theorem finiteChartIntegral_pos (g : J → F → ℝ)
    (hqNonneg : ∀ j y, 0 ≤ q j y) (hqOne : ∀ y, ∑ j, q j y = 1)
    (hqSupp : ∀ j, tsupport (q j) ⊆ (d j).source)
    (hqCont : ∀ j, ContinuousOn (fun y => q j ((d j).symm y)) (d j).target)
    (hgCont : ∀ j, ContinuousOn (g j) (d j).target)
    (hgPos : ∀ j y, y ∈ (d j).target → 0 < g j y) :
    0 < ∑ j, ∫ y in (d j).target, q j ((d j).symm y) * g j y ∂ν := by
  classical
  let ψ (j : J) (y : F) := q j ((d j).symm y) * g j y
  have hNonneg (j : J) (y : F) (hy : y ∈ (d j).target) : 0 ≤ ψ j y :=
    mul_nonneg (hqNonneg j _) (hgPos j y hy).le
  let y₀ : N := Classical.choice inferInstance
  obtain ⟨j, hj⟩ : ∃ j, 0 < q j y₀ := by
    by_contra! hn
    have hSum : (∑ j, q j y₀) ≤ 0 := Finset.sum_nonpos (fun j _ => hn j)
    rw [hqOne] at hSum
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hSum
  have hMember : y₀ ∈ (d j).source := hqSupp j (subset_tsupport _ hj.ne')
  let z₀ := d j y₀
  have hz : z₀ ∈ (d j).target := (d j).map_source hMember
  have hAt : 0 < ψ j z₀ := by
    change 0 < q j ((d j).symm (d j y₀)) * g j z₀
    rw [(d j).left_inv hMember]
    exact mul_pos hj (hgPos j z₀ hz)
  have hI : IntegrableOn (ψ j) (d j).target ν :=
    integrableOn_weightedChartDensity (d j) (q j) (g j) (hqSupp j) (hqCont j) (hgCont j)
  have htOpen : IsOpen {z ∈ (d j).target | 0 < ψ j z} :=
    (show ContinuousOn (ψ j) (d j).target from (hqCont j).mul (hgCont j)).isOpen_inter_preimage
      (d j).open_target (isOpen_Ioi (a := (0 : ℝ)))
  have ht : {z ∈ (d j).target | 0 < ψ j z}.Nonempty := ⟨z₀, hz, hAt⟩
  have hSub : {z ∈ (d j).target | 0 < ψ j z} ⊆ Function.support (ψ j) ∩ (d j).target :=
    fun _ hy => ⟨hy.2.ne', hy.1⟩
  have hPos : 0 < ∫ y in (d j).target, ψ j y ∂ν :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' (d j).open_target.measurableSet).mpr (ae_of_all _ (hNonneg j))) hI).mpr
        ((htOpen.measure_pos ν ht).trans_le (measure_mono hSub))
  exact Finset.sum_pos' (fun i _ => setIntegral_nonneg (d i).open_target.measurableSet (hNonneg i))
    ⟨j, Finset.mem_univ _, hPos⟩

end

end Uniruledness.AbelianCover
