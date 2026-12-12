import Uniruledness.AbelianCover.CanonicalCubeProjectionDensity

/-!
# Removing the branch divisor from a canonical cube Jacobian
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped BigOperators Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "V" => I → ℂ

private theorem solve_branchProduct {d p r k s : ℂ} (hd : d ≠ 0) (hr : r ≠ 0)
    (h : d ^ 3 * p = k * s) : p = (k / (d ^ 3 * r)) * (r * s) := by
  field_simp [hd, hr]
  linear_combination h

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the cubed Jacobian in transverse coordinates is the product
of the squared active branch equations, the Jacobian in the original
base coordinates is the product of all squared branch equations times
a nowhere zero holomorphic germ pulled back from the base. -/
theorem holomorphicProjection_cubedJacobian_eq_branchProduct
    {P e : V → V} {z : V} {b : J → V → ℂ} (S : Finset J) {k : ℂ} (hk : k ≠ 0)
    (hP : AnalyticAt ℂ P z) (he : AnalyticAt ℂ e (P z))
    (he₀ : (complexChartTransitionMatrix e (P z)).det ≠ 0)
    (hb : ∀ j, AnalyticAt ℂ (b j) (P z))
    (hb₀ : ∀ j ∉ S, b j (P z) ≠ 0)
    (hJ : ∀ᶠ v in 𝓝 z, (complexChartTransitionMatrix (e ∘ P) v).det ^ 3 =
      k * ∏ j ∈ S, b j (P v) ^ 2) :
    ∃ U : V → ℂ, AnalyticAt ℂ U (P z) ∧ U (P z) ≠ 0 ∧
      ∀ᶠ v in 𝓝 z, (complexChartTransitionMatrix P v).det ^ 3 =
        U (P v) * ∏ j, b j (P v) ^ 2 := by
  let D (p : V) := (complexChartTransitionMatrix e p).det
  let R (p : V) := ∏ j ∈ Finset.univ \ S, b j p ^ 2
  let U (p : V) := k / (D p ^ 3 * R p)
  have hD : AnalyticAt ℂ D (P z) := complexChartTransitionMatrix_det_analyticAt he
  have hR : AnalyticAt ℂ R (P z) :=
    Finset.analyticAt_fun_prod _ fun j _ => (hb j).pow 2
  have hR₀ : R (P z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hb₀ j (Finset.mem_sdiff.mp hj).2)
  have hDen : AnalyticAt ℂ (fun p : V => D p ^ 3 * R p) (P z) := (hD.pow 3).mul hR
  have hDen₀ : D (P z) ^ 3 * R (P z) ≠ 0 := mul_ne_zero (pow_ne_zero _ he₀) hR₀
  have hkA : AnalyticAt ℂ (fun _ : V => k) (P z) := analyticAt_const
  have hU : AnalyticAt ℂ U (P z) := hkA.div hDen hDen₀
  refine ⟨U, hU, div_ne_zero hk hDen₀, ?_⟩
  have hNonzero : ∀ᶠ p in 𝓝 (P z), D p ≠ 0 ∧ R p ≠ 0 :=
    (hD.continuousAt.eventually (isOpen_compl_singleton.eventually_mem he₀)).and
      (hR.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hR₀))
  filter_upwards [hP.eventually_analyticAt, hP.continuousAt.eventually he.eventually_analyticAt,
    hP.continuousAt.eventually hNonzero, hJ] with v hPv hev hv hJv
  rw [complexChartTransitionMatrix_det_comp hev.differentiableAt hPv.differentiableAt, mul_pow] at hJv
  have hSplit : (∏ j, b j (P v) ^ 2) = R (P v) * ∏ j ∈ S, b j (P v) ^ 2 :=
    (Finset.prod_sdiff (f := fun j => b j (P v) ^ 2) S.subset_univ).symm
  rw [hSplit]
  change (complexChartTransitionMatrix P v).det ^ 3 =
    (k / (D (P v) ^ 3 * R (P v))) * (R (P v) * ∏ j ∈ S, b j (P v) ^ 2)
  exact solve_branchProduct hv.1 hv.2 hJv

end

end Uniruledness.AbelianCover
