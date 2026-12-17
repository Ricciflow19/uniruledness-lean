import Uniruledness.AbelianCover.PlaneCauchyTransform

/-!
# Solving the plane equation in a differentiable family
-/

namespace Uniruledness.AbelianCover

open Complex Filter MeasureTheory Set
open scoped ContDiff Convolution Topology

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {s : Set P} {K : Set ℂ} {g : P → ℂ → ℂ}

private abbrev kernel (z : ℂ) := z⁻¹
private abbrev multiplication := ContinuousLinearMap.mul ℝ ℂ
private abbrev factor := ((2 * Real.pi : ℝ) : ℂ)⁻¹

/-- Transform in the complex coordinate, with the other coordinates
treated as parameters. -/
def planeCauchyTransformFamily (g : P → ℂ → ℂ) (q : P × ℂ) : ℂ :=
  planeCauchyTransform (g q.1) q.2

theorem planeCauchyTransformFamily_contDiffOn {n : ℕ∞}
    (hs : IsOpen s) (hK : IsCompact K) (hSupp : ∀ p z, p ∈ s → z ∉ K → g p z = 0)
    (hg : ContDiffOn ℝ n (Function.uncurry g) (s ×ˢ univ)) :
    ContDiffOn ℝ n (planeCauchyTransformFamily g) (s ×ˢ univ) :=
  contDiffOn_const.mul
    (contDiffOn_convolution_right_with_param multiplication hs hK hSupp complexInv_locallyIntegrable hg)

private theorem slice_contDiff {n : ℕ∞} (hg : ContDiffOn ℝ n (Function.uncurry g) (s ×ˢ univ))
    {p : P} (hp : p ∈ s) : ContDiff ℝ n (g p) := by
  rw [← contDiffOn_univ]
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hp, mem_univ z⟩

/-- The family equation is solved on every slice of the parameter domain. -/
theorem antiHolomorphicFunctionDifferential_planeCauchyTransformFamily
    (hK : IsCompact K) (hSupp : ∀ p z, p ∈ s → z ∉ K → g p z = 0)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (s ×ˢ univ))
    {p : P} (hp : p ∈ s) (z : ℂ) :
    antiHolomorphicFunctionDifferential (fun w => planeCauchyTransformFamily g (p, w)) 1 z = g p z :=
  antiHolomorphicFunctionDifferential_planeCauchyTransform (slice_contDiff hg hp)
    (HasCompactSupport.intro hK (fun w hw => hSupp p w hp hw)) z

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem slice_fderiv_hasCompactSupport
    (hs : IsOpen s) (hK : IsCompact K)
    (hSupp : ∀ p z, p ∈ s → z ∉ K → g p z = 0) {p : P} (hp : p ∈ s) :
    HasCompactSupport (fun z => fderiv ℝ (Function.uncurry g) (p, z)) := by
  apply HasCompactSupport.intro hK
  intro z hz
  apply (hasFDerivAt_zero_of_eventually_const (0 : ℂ) ?_).fderiv
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (hs.mem_nhds hp) (hK.isClosed.isOpen_compl.mem_nhds hz)] with w hw
  exact hSupp w.1 w.2 hw.1 hw.2

private theorem slice_fderiv_continuous
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 (Function.uncurry g) (s ×ˢ univ))
    {p : P} (hp : p ∈ s) :
    Continuous (fun z => fderiv ℝ (Function.uncurry g) (p, z)) :=
  (hg.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl).comp_continuous
    (continuous_const.prodMk continuous_id) fun z => ⟨hp, mem_univ z⟩

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed directional derivative of the family can be taken under
the Cauchy integral. -/
theorem planeCauchyTransformFamily_fderiv_apply
    (hs : IsOpen s) (hK : IsCompact K) (hSupp : ∀ p z, p ∈ s → z ∉ K → g p z = 0)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (s ×ˢ univ))
    {p : P} (hp : p ∈ s) (z : ℂ) (v : P × ℂ) :
    fderiv ℝ (planeCauchyTransformFamily g) (p, z) v =
      planeCauchyTransform (fun w => fderiv ℝ (Function.uncurry g) (p, w) v) z := by
  have h := (hasFDerivAt_convolution_right_with_param multiplication hs hK hSupp
    complexInv_locallyIntegrable hg (p, z) hp).const_smul factor
  have he := congrArg (fun L : P × ℂ →L[ℝ] ℂ => L v) h.fderiv
  change fderiv ℝ (planeCauchyTransformFamily g) (p, z) v =
    factor * (kernel ⋆[multiplication.precompR (P × ℂ)] fun w => fderiv ℝ (Function.uncurry g) (p, w)) z v at he
  rw [convolution_precompR_apply multiplication complexInv_locallyIntegrable
    (slice_fderiv_hasCompactSupport hs hK hSupp hp) (slice_fderiv_continuous hs hg hp)] at he
  exact he

variable [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cauchy transform in one coordinate commutes with
antiholomorphic derivatives in the other coordinates. -/
theorem planeCauchyTransformFamily_antiHolomorphicParameter
    (hs : IsOpen s) (hK : IsCompact K) (hSupp : ∀ p z, p ∈ s → z ∉ K → g p z = 0)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (s ×ˢ univ))
    {p : P} (hp : p ∈ s) (z : ℂ) (v : P) :
    antiHolomorphicFunctionDifferential (planeCauchyTransformFamily g) (v, 0) (p, z) =
      planeCauchyTransform (fun w => antiHolomorphicFunctionDifferential (Function.uncurry g) (v, 0) (p, w)) z := by
  let D (w : ℂ) := fderiv ℝ (Function.uncurry g) (p, w)
  let u : P × ℂ := (v, 0)
  have hSuppD := slice_fderiv_hasCompactSupport hs hK hSupp hp
  have hContD := slice_fderiv_continuous hs hg hp
  have hInt (u' : P × ℂ) : Integrable (fun t : ℂ => kernel t * D (z - t) u') volume := by
    have hv := hSuppD.comp_left (g := fun L => L u') rfl
    exact hv.convolutionExists_right multiplication complexInv_locallyIntegrable
      (hContD.clm_apply continuous_const) z
  have hD (v' : P × ℂ) :
      fderiv ℝ (planeCauchyTransformFamily g) (p, z) v' =
        factor * ∫ t : ℂ, kernel t * D (z - t) v' :=
    planeCauchyTransformFamily_fderiv_apply hs hK hSupp hg hp z v'
  change fderiv ℝ (planeCauchyTransformFamily g) (p, z) u +
    I * fderiv ℝ (planeCauchyTransformFamily g) (p, z) (I • u) =
    factor * ∫ t : ℂ, kernel t * (D (z - t) u + I * D (z - t) (I • u))
  rw [hD u, hD (I • u), mul_left_comm I factor, ← mul_add, ← integral_const_mul,
    ← integral_add (hInt u) ((hInt (I • u)).const_mul I)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  ring

end

end Uniruledness.AbelianCover
