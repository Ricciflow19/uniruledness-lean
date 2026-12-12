import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Uniruledness.AbelianCover.ToricBranchTransverseLine

/-!
# Contraction of outer loops of the degree-one transverse slice
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

abbrev toricBranchLineExterior := {z : ℂ // 5 < ‖z‖}

private abbrev InfinityDisk := Metric.ball (0 : ℂ) (1 / 5)

private theorem toricBranchLineOffsets_norm_le (b : Fin 4) : ‖toricBranchLineOffsets b‖ ≤ 5 := by
  fin_cases b <;> norm_num [toricBranchLineOffsets]

private theorem toricBranchLine_infinityDisk_mem_complement (t : InfinityDisk) :
    toricComplexVertexMap 7 ![0, t.val, t.val] ∈ toricComplexBranchComplement := by
  rw [toricComplexBranchComplement_iff_avoids_divisors]
  intro b
  rw [toricComplexBranchDivisor_chart 7 _ (toricComplexVertexMap_schemePoint 7),
    toricBranchLine_infinity_branch_value]
  intro hz
  have h : toricBranchLineOffsets b * t.val = -1 := by linear_combination hz
  have ht : ‖t.val‖ < 1 / 5 := by simpa only [Metric.mem_ball, dist_zero_right] using t.property
  have hlt : ‖toricBranchLineOffsets b * t.val‖ < 1 := by
    rw [norm_mul]
    have hle := mul_le_mul_of_nonneg_right (toricBranchLineOffsets_norm_le b) (norm_nonneg t.val)
    linarith
  rw [h, norm_neg, norm_one] at hlt
  exact (lt_irrefl _ hlt)

private theorem exterior_ne_zero (z : toricBranchLineExterior) : z.val ≠ 0 := by
  intro h
  have hNorm := z.property
  rw [h, norm_zero] at hNorm
  norm_num at hNorm

private theorem exterior_inv_mem (z : toricBranchLineExterior) : z.val⁻¹ ∈ InfinityDisk := by
  have hz : 5 < ‖z.val‖ := z.property
  have hp : 0 < ‖z.val‖ := by linarith
  rw [Metric.mem_ball, dist_zero_right, norm_inv, inv_eq_one_div, div_lt_iff₀ hp]
  linarith

private def infinityMap : C(InfinityDisk, toricComplexBranchComplement) where
  toFun t := ⟨toricComplexVertexMap 7 ![0, t.val, t.val], toricBranchLine_infinityDisk_mem_complement t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (toricComplexVertexMap_openEmbedding 7).continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [continuous_subtype_val, continuous_const]

private def exteriorReciprocal : C(toricBranchLineExterior, InfinityDisk) where
  toFun z := ⟨z.val⁻¹, exterior_inv_mem z⟩
  continuous_toFun := (continuous_subtype_val.inv₀ exterior_ne_zero).subtype_mk exterior_inv_mem

/-- A loop outside the disk containing all four branch points is
null homotopic in the global toric branch complement. -/
theorem toricBranchLine_exterior_loop_nullHomotopic {x : toricBranchLineExterior} (p : Path x x) :
    ∃ (o : toricComplexBranchComplement) (q : Path o o),
      (∀ s, (q s).val = toricComplexVertexMap 2 ![0, 1, (p s).val]) ∧ q.Homotopic (Path.refl o) := by
  let o := infinityMap (exteriorReciprocal x)
  let P := p.map exteriorReciprocal.continuous
  let Q := P.map infinityMap.continuous
  refine ⟨o, Q, fun s => ?_, ?_⟩
  · exact (toricBranchLine_vertexMap_overlap (p s).val (exterior_ne_zero (p s))).symm
  · letI : ContractibleSpace InfinityDisk := (convex_ball 0 (1 / 5 : ℝ)).contractibleSpace
      ⟨0, Metric.mem_ball_self (by norm_num)⟩
    letI : SimplyConnectedSpace InfinityDisk := inferInstance
    exact (SimplyConnectedSpace.paths_homotopic P (Path.refl (exteriorReciprocal x))).map infinityMap

end

end Uniruledness.AbelianCover
