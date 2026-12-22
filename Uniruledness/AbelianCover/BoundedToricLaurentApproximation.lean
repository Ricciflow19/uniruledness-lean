import Uniruledness.AbelianCover.BoundedToricLaurentCoefficients
import Uniruledness.AbelianCover.DenseHolomorphicExtension
import Uniruledness.AbelianCover.ToricLaurentExtension

/-!
# Uniform Laurent approximation on inner products of disks and annuli
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev domain (l R : Fin 3 → ℝ) := boundedAnnularCoordinates Finset.univ l R

/-- Lower bounds of the inner product, preserving the filled
coordinates of the original radial product. -/
def shrinkAnnularLower (l a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if l i < 0 then l i else a i

/-- The filled coordinates are exactly those with negative lower bound. -/
def annularPuncturedIndices (l : Fin 3 → ℝ) : Finset (Fin 3) :=
  Finset.univ.filter fun i => 0 ≤ l i

private theorem zpow_le_of_negative {l r : ℝ} (hl : 0 < l) (h : l ≤ r) {n : ℤ} (hn : n < 0) :
    r ^ n ≤ l ^ n := by
  have hPow : l ^ (-n) ≤ r ^ (-n) := zpow_le_zpow_left₀ (by omega) hl.le h
  calc
    r ^ n = (r ^ (-n))⁻¹ := by rw [← zpow_neg, neg_neg]
    _ ≤ (l ^ (-n))⁻¹ := (inv_le_inv₀ (zpow_pos (hl.trans_le h) _) (zpow_pos hl _)).mpr hPow
    _ = l ^ n := by rw [← zpow_neg, neg_neg]

set_option maxHeartbeats 10400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a smaller radial product, every holomorphic function on the
larger product admits a uniform finite Laurent approximation. The
approximant is holomorphic wherever the original punctured coordinates
are nonzero, including at zero in every filled coordinate. -/
theorem exists_laurent_approximation_on_inner_product {l R a b t : Fin 3 → ℝ} {f : V → ℂ}
    (hf : DifferentiableOn ℂ f (domain l R))
    (ht : InteriorPolyradius l R t) (ha : InteriorPolyradius l R a) (hb : InteriorPolyradius l R b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : V → ℂ, DifferentiableOn ℂ p (puncturedCoordinates (annularPuncturedIndices l)) ∧
      ∀ z ∈ domain (shrinkAnnularLower l a) b, ‖f z - p z‖ < ε := by
  classical
  let W := domain (shrinkAnnularLower l a) b
  let J := annularPuncturedIndices l
  let C := toricLaurentCoefficientAtRadii f t
  let F (m : Ray) (z : V) := toricLaurentMonomial z m • C m
  have hW : IsOpen W := boundedAnnularCoordinates_isOpen _ _ _
  have hSub : W ⊆ domain l R := by
    intro z hz i hi
    have hZi := hz i hi
    refine ⟨?_, hZi.2.trans (hb i).2.2⟩
    by_cases h : l i < 0
    · exact h.trans_le (norm_nonneg (z i))
    · have hl : a i < ‖z i‖ := by simpa only [shrinkAnnularLower, ite_eq_right h] using hZi.1
      exact (ha i).2.1.trans hl
  have hWJ : W ⊆ puncturedCoordinates J := by
    intro z hz i hi
    have hli : 0 ≤ l i := (Finset.mem_filter.mp hi).2
    have hh : a i < ‖z i‖ := by
      simpa only [shrinkAnnularLower, ite_eq_right (not_lt.mpr hli)] using (hz i (Finset.mem_univ i)).1
    exact norm_pos_iff.mp ((ha i).1.trans hh)
  have hSupport (m : Ray) (hC : C m ≠ 0) (i : Fin 3) (hi : i ∉ J) : 0 ≤ toricLaurentExponent m i := by
    by_contra hn
    have hl : l i < 0 := lt_of_not_ge (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    exact hC (boundedToricLaurentCoefficientAtRadii_eq_zero_of_filled hf ht m hl (lt_of_not_ge hn))
  have hF (m : Ray) : DifferentiableOn ℂ (F m) (puncturedCoordinates J) :=
    toricMonomialTerm_differentiableOn J C hSupport m
  let r (s : Fin 3 → Bool) (i : Fin 3) := if s i then b i else a i
  have hr (s : Fin 3 → Bool) : InteriorPolyradius l R (r s) := by
    intro i
    dsimp only [r]
    split
    · exact hb i
    · exact ha i
  let M (m : Ray) := ∑ s : Fin 3 → Bool, ‖C m‖ * toricLaurentRadiusWeight (r s) m
  have hM : Summable M := summable_sum (fun s _ => boundedToricLaurentCoefficient_summable_at_radius hf ht (hr s))
  have hBound (m : Ray) (z : V) (hz : z ∈ W) : ‖F m z‖ ≤ M m := by
    have hM₀ (s : Fin 3 → Bool) : 0 ≤ ‖C m‖ * toricLaurentRadiusWeight (r s) m :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (zpow_nonneg (hr s 0).1.le _)
        (zpow_nonneg (hr s 1).1.le _)) (zpow_nonneg (hr s 2).1.le _))
    by_cases hC : C m = 0
    · simp only [F, hC, smul_zero, norm_zero]
      exact Finset.sum_nonneg fun s _ => hM₀ s
    let s (i : Fin 3) : Bool := decide (0 ≤ toricLaurentExponent m i)
    have hP (i : Fin 3) : ‖z i‖ ^ toricLaurentExponent m i ≤ (r s i) ^ toricLaurentExponent m i := by
      have hZi := hz i (Finset.mem_univ i)
      by_cases hi : 0 ≤ toricLaurentExponent m i
      · simpa [r, s, hi] using zpow_le_zpow_left₀ hi (norm_nonneg (z i)) hZi.2.le
      · have hI : i ∈ J := by
          by_contra hJ
          exact hi (hSupport m hC i hJ)
        have hli : 0 ≤ l i := (Finset.mem_filter.mp hI).2
        have hLo : a i < ‖z i‖ := by
          simpa only [shrinkAnnularLower, ite_eq_right (not_lt.mpr hli)] using hZi.1
        simpa [r, s, hi] using zpow_le_of_negative (ha i).1 hLo.le (lt_of_not_ge hi)
    have hProduct : ‖toricLaurentMonomial z m‖ ≤ toricLaurentRadiusWeight (r s) m := by
      rw [toricLaurentMonomial, norm_mul, norm_mul, Complex.norm_zpow, Complex.norm_zpow, Complex.norm_zpow]
      exact mul_le_mul (mul_le_mul (hP 0) (hP 1) (zpow_nonneg (norm_nonneg _) _) (zpow_nonneg (hr s 0).1.le _))
        (hP 2) (zpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (zpow_nonneg (hr s 0).1.le _) (zpow_nonneg (hr s 1).1.le _))
    change ‖toricLaurentMonomial z m • C m‖ ≤ M m
    rw [norm_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hProduct (norm_nonneg _)).trans
      (Finset.single_le_sum (fun s _ => hM₀ s) (Finset.mem_univ s))
  have hDense : Dense (puncturedCoordinates (Finset.univ : Finset (Fin 3))) := by
    simpa [puncturedCoordinates, Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  have hEq : EqOn (fun z => ∑' m, F m z) f W := by
    apply continuousOn_eqOn_of_dense hDense hW
      (continuousOn_tsum (fun m => (hF m).continuousOn.mono hWJ) hM hBound)
      (hf.continuousOn.mono hSub)
    intro z hz
    exact (boundedToricLaurentExpansion_hasSum hf ht (hSub hz.1) (fun i => hz.2 i (Finset.mem_univ i))).tsum_eq
  have hUniform := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hM hBound) ε hε
  obtain ⟨K, hK⟩ := hUniform.exists
  refine ⟨fun z => ∑ m ∈ K, F m z, DifferentiableOn.fun_sum (fun m _ => hF m), ?_⟩
  intro z hz
  simpa only [dist_eq_norm, hEq hz] using hK z hz

end

end Uniruledness.AbelianCover
