import Uniruledness.AbelianCover.KahlerMetricFrameChange

/-!
# Canonical cube densities in projection coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ

/-- The determinant of the chart transition matrix is the determinant
of the complex derivative as a linear endomorphism. -/
theorem complexChartTransitionMatrix_det_eq_fderiv_det (F : V → V) (y : V) :
    (complexChartTransitionMatrix F y).det = (fderiv ℂ F y).toLinearMap.det := by
  exact LinearMap.det_toMatrix (Pi.basisFun ℂ I) _

/-- The determinant of a composition of holomorphic coordinate maps
is the product of their complex derivative determinants. -/
theorem complexChartTransitionMatrix_det_comp {F G : V → V} {y : V}
    (hF : DifferentiableAt ℂ F (G y)) (hG : DifferentiableAt ℂ G y) :
    (complexChartTransitionMatrix (F ∘ G) y).det =
      (complexChartTransitionMatrix F (G y)).det * (complexChartTransitionMatrix G y).det := by
  rw [complexChartTransitionMatrix_det_eq_fderiv_det, fderiv_comp y hF hG,
    complexChartTransitionMatrix_det_eq_fderiv_det, complexChartTransitionMatrix_det_eq_fderiv_det]
  exact LinearMap.det_comp (fderiv ℂ F (G y)).toLinearMap (fderiv ℂ G y).toLinearMap

variable {X : Type*} [TopologicalSpace X]

/-- The complex chart Jacobian determinants satisfy the cocycle law
at points in the common domain of three charts. -/
theorem complexChartTransitionMatrix_det_cocycle
    (c d e : OpenPartialHomeomorph X V) {x : X}
    (hc : x ∈ c.source) (hd : x ∈ d.source)
    (hCD : DifferentiableAt ℂ (c.symm.trans d) (c x))
    (hDE : DifferentiableAt ℂ (d.symm.trans e) (d x)) :
    (complexChartTransitionMatrix (c.symm.trans e) (c x)).det =
      (complexChartTransitionMatrix (d.symm.trans e) (d x)).det *
        (complexChartTransitionMatrix (c.symm.trans d) (c x)).det := by
  let T := c.symm.trans d
  let S := d.symm.trans e
  have hSource : c x ∈ T.source := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ d.source
    rw [c.left_inv hc]
    exact ⟨c.map_source hc, hd⟩
  have hAt : T (c x) = d x := congrArg d (c.left_inv hc)
  have hNear : (c.symm.trans e : V → V) =ᶠ[𝓝 (c x)] (S : V → V) ∘ T := by
    filter_upwards [T.open_source.eventually_mem hSource] with y hy
    change y ∈ c.target ∧ c.symm y ∈ d.source at hy
    change e (c.symm y) = e (d.symm (d (c.symm y)))
    rw [d.left_inv hy.2]
  have hS : DifferentiableAt ℂ S (T (c x)) := hAt.symm ▸ hDE
  rw [complexChartTransitionMatrix_det_eq_fderiv_det, hNear.fderiv_eq (𝕜 := ℂ),
    ← complexChartTransitionMatrix_det_eq_fderiv_det, complexChartTransitionMatrix_det_comp hS hCD, hAt]

/-- Express a canonical cube density from a chart in the coframe given
by the derivative of a projection coordinate map. -/
def canonicalCubeProjectionDensity (c : OpenPartialHomeomorph X V) (q : V → ℝ)
    (F : X → V) (x : X) : ℝ :=
  q (c x) * Complex.normSq ((complexChartTransitionMatrix (F ∘ c.symm) (c x)).det ^ 3)

/-- The density in the projection coframe is independent of the atlas
chart used to calculate it. -/
theorem canonicalCubeProjectionDensity_eq_of_transition
    (c d : OpenPartialHomeomorph X V) (q r : V → ℝ) (F : X → V) {x : X}
    (hc : x ∈ c.source) (hd : x ∈ d.source)
    (hT : DifferentiableAt ℂ (c.symm.trans d) (c x))
    (hDet : (complexChartTransitionMatrix (c.symm.trans d) (c x)).det ≠ 0)
    (hF : DifferentiableAt ℂ (F ∘ d.symm) (d x))
    (hFrame : q (c x) = r (d x) * Complex.normSq
      ((((complexChartTransitionMatrix (c.symm.trans d) (c x)).det)⁻¹) ^ 3)) :
    canonicalCubeProjectionDensity c q F x = canonicalCubeProjectionDensity d r F x := by
  let T := c.symm.trans d
  have hx : c x ∈ T.source := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ d.source
    exact ⟨c.map_source hc, (c.left_inv hc).symm ▸ hd⟩
  have hAt : T (c x) = d x := by
    change d (c.symm (c x)) = d x
    rw [c.left_inv hc]
  have hNear : F ∘ c.symm =ᶠ[𝓝 (c x)] (F ∘ d.symm) ∘ T := by
    filter_upwards [T.open_source.eventually_mem hx] with y hy
    change y ∈ c.target ∧ c.symm y ∈ d.source at hy
    change F (c.symm y) = F (d.symm (d (c.symm y)))
    rw [d.left_inv hy.2]
  have hFAt : DifferentiableAt ℂ (F ∘ d.symm) (T (c x)) := hAt.symm ▸ hF
  have hComp : (complexChartTransitionMatrix (F ∘ c.symm) (c x)).det =
      (complexChartTransitionMatrix (F ∘ d.symm) (d x)).det *
        (complexChartTransitionMatrix T (c x)).det := by
    simp only [complexChartTransitionMatrix_det_eq_fderiv_det, hNear.fderiv_eq (𝕜 := ℂ)]
    rw [← complexChartTransitionMatrix_det_eq_fderiv_det, complexChartTransitionMatrix_det_comp hFAt hT, hAt,
      complexChartTransitionMatrix_det_eq_fderiv_det, complexChartTransitionMatrix_det_eq_fderiv_det]
  unfold canonicalCubeProjectionDensity
  rw [hFrame, hComp, mul_pow, map_mul]
  let a := (complexChartTransitionMatrix T (c x)).det
  have hCancel : Complex.normSq (a⁻¹ ^ 3) * Complex.normSq (a ^ 3) = 1 := by
    rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hDet, one_pow, map_one]
  change (r (d x) * Complex.normSq (a⁻¹ ^ 3)) *
    (Complex.normSq ((complexChartTransitionMatrix (F ∘ d.symm) (d x)).det ^ 3) *
      Complex.normSq (a ^ 3)) = _
  rw [mul_mul_mul_comm (r (d x)), hCancel, mul_one]

/-- A holomorphic change of projection coordinates multiplies the
canonical cube density by the squared norm of its cubed Jacobian. -/
theorem canonicalCubeProjectionDensity_comp
    (c : OpenPartialHomeomorph X V) (q : V → ℝ) {F G : X → V} {T : V → V} {x : X}
    (hc : x ∈ c.source) (hNear : G =ᶠ[𝓝 x] T ∘ F)
    (hF : DifferentiableAt ℂ (F ∘ c.symm) (c x)) (hT : DifferentiableAt ℂ T (F x)) :
    canonicalCubeProjectionDensity c q G x = canonicalCubeProjectionDensity c q F x *
      Complex.normSq ((complexChartTransitionMatrix T (F x)).det ^ 3) := by
  have hAt : (F ∘ c.symm) (c x) = F x := congrArg F (c.left_inv hc)
  have hSymm : ContinuousAt c.symm (c x) :=
    c.symm.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hc))
  have hComp : G ∘ c.symm =ᶠ[𝓝 (c x)] T ∘ (F ∘ c.symm) := by
    apply hNear.comp_tendsto
    simpa only [c.left_inv hc] using hSymm.tendsto
  have hTAt : DifferentiableAt ℂ T ((F ∘ c.symm) (c x)) := hAt.symm ▸ hT
  have hDet : (complexChartTransitionMatrix (G ∘ c.symm) (c x)).det =
      (complexChartTransitionMatrix T (F x)).det *
        (complexChartTransitionMatrix (F ∘ c.symm) (c x)).det := by
    rw [complexChartTransitionMatrix_det_eq_fderiv_det, hComp.fderiv_eq (𝕜 := ℂ),
      ← complexChartTransitionMatrix_det_eq_fderiv_det, complexChartTransitionMatrix_det_comp hTAt hF, hAt]
  unfold canonicalCubeProjectionDensity
  rw [hDet, mul_pow, map_mul]
  ring

/-- The coordinate expression for a projection density is twice
differentiable along a holomorphic parametrization. -/
theorem canonicalCubeProjectionDensity_contDiffAt_along
    (c : OpenPartialHomeomorph X V) (q : V → ℝ) (F : X → V)
    {L : ℂ → X} {z : ℂ} (hL : AnalyticAt ℂ (c ∘ L) z)
    (hq : ContDiffAt ℝ 2 q (c (L z)))
    (hF : AnalyticAt ℂ (F ∘ c.symm) (c (L z))) :
    ContDiffAt ℝ 2 (fun w => canonicalCubeProjectionDensity c q F (L w)) z := by
  let g := c ∘ L
  let J (y : V) := (complexChartTransitionMatrix (F ∘ c.symm) y).det ^ 3
  have hg : ContDiffAt ℝ 2 g z := (hL.contDiffAt : ContDiffAt ℂ 2 g z).restrict_scalars ℝ
  have hJ : AnalyticAt ℂ J (g z) := (complexChartTransitionMatrix_det_analyticAt hF).pow 3
  have hA : ContDiffAt ℝ 2 (J ∘ g) z :=
    ((hJ.comp hL).contDiffAt : ContDiffAt ℂ 2 (J ∘ g) z).restrict_scalars ℝ
  have hRe := Complex.reCLM.contDiff.contDiffAt.comp z hA
  have hIm := Complex.imCLM.contDiff.contDiffAt.comp z hA
  have hNorm : ContDiffAt ℝ 2 (fun w => Complex.normSq (J (g w))) z := by
    simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply] using (hRe.mul hRe).add (hIm.mul hIm)
  exact (hq.comp z hg).mul hNorm

end

end Uniruledness.AbelianCover
