import Uniruledness.AbelianCover.FermatFlatOverlapTranslations
import Uniruledness.AbelianCover.FermatProjectiveComplexCharts

/-!
# Matching Fermat graph charts in the projective overlaps
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped Topology

noncomputable section

private theorem fermatEquation_change_first {x y : ℂ}
    (h : x ^ 3 + y ^ 3 = -1) (hx : x ≠ 0) : (y / x) ^ 3 + x⁻¹ ^ 3 = -1 := by
  have hInv : x⁻¹ ^ 3 = 1 / x ^ 3 := by field_simp [hx]
  rw [div_pow, hInv, ← add_div]
  apply (div_eq_iff (pow_ne_zero 3 hx)).mpr
  linear_combination h

private theorem fermatEquation_change_second {x y : ℂ}
    (h : x ^ 3 + y ^ 3 = -1) (hy : y ≠ 0) : y⁻¹ ^ 3 + (x / y) ^ 3 = -1 := by
  rw [add_comm]
  exact fermatEquation_change_first ((add_comm _ _).trans h) hy

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized Fermat graph in the first cyclic projective
overlap determines the second local graph and its primitive. -/
theorem fermatProjectiveFirstGraph_flatOverlap {ψ χ F G : ℂ → ℂ} {a : ℂ}
    (ha : a ≠ 0)
    (hF : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
      HasDerivAt F (ψ z - z * deriv ψ z) z)
    (hG : ∀ᶠ w in 𝓝 (ψ a / a), AnalyticAt ℂ χ w ∧ HasDerivAt G (χ w - w * deriv χ w) w)
    (hGraph : ∀ᶠ v : ℂ × ℂ in 𝓝 (ψ a / a, a⁻¹),
      v.1 ^ 3 + v.2 ^ 3 = -1 ↔ v.2 = χ v.1) :
    ∃ b : ℂ, ∀ᶠ z in 𝓝 a, G (ψ z / z) = F z + b := by
  have hC : ContinuousAt (fun z => (ψ z / z, z⁻¹)) a :=
    (hF.self_of_nhds.1.continuousAt.div continuousAt_id ha).prodMk (continuousAt_id.inv₀ ha)
  apply fermatFlatPrimitive_change_first_eq_add ha hF hG
  filter_upwards [hC.eventually hGraph, hF, isOpen_compl_singleton.eventually_mem ha] with z hg hf hz
  exact (hg.mp (fermatEquation_change_first hf.2.1 hz)).symm

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized Fermat graph in the other cyclic projective
overlap likewise makes the flat coordinates differ by a translation. -/
theorem fermatProjectiveSecondGraph_flatOverlap {ψ χ F G : ℂ → ℂ} {a : ℂ}
    (ha : ψ a ≠ 0)
    (hF : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
      HasDerivAt F (ψ z - z * deriv ψ z) z)
    (hG : ∀ᶠ w in 𝓝 (ψ a)⁻¹, AnalyticAt ℂ χ w ∧ HasDerivAt G (χ w - w * deriv χ w) w)
    (hGraph : ∀ᶠ v : ℂ × ℂ in 𝓝 ((ψ a)⁻¹, a / ψ a),
      v.1 ^ 3 + v.2 ^ 3 = -1 ↔ v.2 = χ v.1) :
    ∃ b : ℂ, ∀ᶠ z in 𝓝 a, G (ψ z)⁻¹ = F z + b := by
  have hψ : ContinuousAt ψ a := hF.self_of_nhds.1.continuousAt
  have hC : ContinuousAt (fun z => ((ψ z)⁻¹, z / ψ z)) a :=
    (hψ.inv₀ ha).prodMk (continuousAt_id.div hψ ha)
  apply fermatFlatPrimitive_change_second_eq_add ha hF hG
  filter_upwards [hC.eventually hGraph, hF, hψ.eventually (isOpen_compl_singleton.eventually_mem ha)] with z hg hf hz
  exact (hg.mp (fermatEquation_change_second hf.2.1 hz)).symm

end

end Uniruledness.AbelianCover
