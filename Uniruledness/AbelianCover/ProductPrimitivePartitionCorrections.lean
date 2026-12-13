import Uniruledness.AbelianCover.ProductPrimitivePotentialCocycle

/-!
# Partition of unity corrections for local product primitives
-/

namespace Uniruledness.AbelianCover

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [Fintype J]

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((a i).symm.trans (a j)) x

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}

variable {s : M → I} {o : M}
  {η : closedChartTwoForms (holomorphicProductCharts c d) (A (holomorphicProductCharts c d))}
  {α : ∀ j, NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o)}
  (g : NormalizedProductOverlapPotentials α) (ρ : J → N → ℝ)

/-- The correction on the chart indexed by the right factor sums its
overlap potentials with the given partition weights. -/
def productPrimitivePartitionCorrection (j : J) (p : M × N) : ℝ :=
  ∑ k, ρ k p.2 * g.potential j k (p.1, d j p.2)

private theorem partitionWeight_eq_zero_off_source
    (hSupp : ∀ k, tsupport (ρ k) ⊆ (d k).source)
    (k : J) (q : N) (hq : q ∉ (d k).source) : ρ k q = 0 := by
  by_contra h
  exact hq (hSupp k (subset_tsupport (ρ k) h))

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Subordination of the partition makes the correction smooth on
each product chart, including where an overlap potential leaves its domain. -/
theorem productPrimitivePartitionCorrection_contDiffOn
    (hSupp : ∀ k, tsupport (ρ k) ⊆ (d k).source)
    (hρ : ∀ j k, ContDiffOn ℝ ∞ (fun y => ρ k ((d j).symm y)) (d j).target)
    (i : I) (j : J) :
    ContDiffOn ℝ ∞ (fun z : E × F =>
      productPrimitivePartitionCorrection g ρ j ((c i).symm z.1, (d j).symm z.2))
      ((c i).target ×ˢ (d j).target) := by
  intro z hz
  let q := (d j).symm z.2
  have hQ : ContinuousAt (fun w : E × F => (d j).symm w.2) z :=
    ((d j).symm.continuousAt hz.2).comp continuousAt_snd
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.sum
  intro k _
  by_cases hq : q ∈ (d k).source
  · let U := (d j).symm.trans (d k)
    have hZ : z ∈ (c i).target ×ˢ U.source := ⟨hz.1, ⟨hz.2, hq⟩⟩
    have hG := (g.smooth j k i).contDiffAt (((c i).open_target.prod U.open_source).mem_nhds hZ)
    have hW : ContDiffAt ℝ ∞ (fun w : E × F => ρ k ((d j).symm w.2)) z :=
      ((hρ j k).contDiffAt ((d j).open_target.mem_nhds hz.2)).comp z contDiffAt_snd
    refine (hW.mul hG).congr_of_eventuallyEq ?_
    have hC : ContinuousAt (Prod.snd : E × F → F) z := continuousAt_snd
    filter_upwards [hC.eventually ((d j).open_target.eventually_mem hz.2)] with w hw
    change ρ k ((d j).symm w.2) * g.potential j k ((c i).symm w.1, d j ((d j).symm w.2)) =
      ρ k ((d j).symm w.2) * g.potential j k ((c i).symm w.1, w.2)
    rw [(d j).right_inv hw]
  · have hN : q ∉ tsupport (ρ k) := fun h => hq (hSupp k h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hQ.eventually ((isClosed_tsupport (ρ k)).isOpen_compl.eventually_mem hN)] with w hw
    have hZero : ρ k ((d j).symm w.2) = 0 := by
      by_contra h
      exact hw (subset_tsupport (ρ k) h)
    change ρ k ((d j).symm w.2) * g.potential j k ((c i).symm w.1, d j ((d j).symm w.2)) = 0
    rw [hZero, zero_mul]

variable [CompleteSpace E] [CompleteSpace F]

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The partition corrections have the prescribed differences on overlaps. -/
theorem productPrimitivePartitionCorrection_sub [PreconnectedSpace M]
    (hs : ∀ p, p ∈ (c (s p)).source)
    (hd : ∀ j k u, u ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ ((d j).symm.trans (d k)) u)
    (hSupp : ∀ k, tsupport (ρ k) ⊆ (d k).source) (hSum : ∀ q, ∑ k, ρ k q = 1)
    (j l : J) (p : M) (q : N) (hj : q ∈ (d j).source) (hl : q ∈ (d l).source) :
    productPrimitivePartitionCorrection g ρ j (p, q) - productPrimitivePartitionCorrection g ρ l (p, q) =
      g.potential j l (p, d j q) := by
  classical
  unfold productPrimitivePartitionCorrection
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ρ k q * g.potential j l (p, d j q) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : q ∈ (d k).source
      · have h := normalizedProductOverlapPotential_cocycle g hd hs j l k p q hj hl hk
        change ρ k q * g.potential j k (p, d j q) - ρ k q * g.potential l k (p, d l q) =
          ρ k q * g.potential j l (p, d j q)
        rw [← h]
        ring
      · simp [partitionWeight_eq_zero_off_source ρ hSupp k q hk]
    _ = _ := by rw [← Finset.sum_mul, hSum, one_mul]

end

end Uniruledness.AbelianCover
