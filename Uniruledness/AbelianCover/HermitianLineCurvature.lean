import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# Curvature under tensor products and holomorphic changes of line frame
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The real conjugate-potential curvature of a Hermitian line density. -/
def hermitianLineCurvature (m : E → ℝ) (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (complexPotentialOneForm (fun y => Real.log (m y))) x

/-- The curvature of a real potential depends only on its germ. -/
theorem conjugatePotentialCurvature_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    extDeriv (complexPotentialOneForm f) x = extDeriv (complexPotentialOneForm g) x := by
  have hForms : complexPotentialOneForm f =ᶠ[𝓝 x] complexPotentialOneForm g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexPotentialOneForm, hy]
  exact hForms.extDeriv_eq

/-- The curvature at a point depends only on the germ of the metric density. -/
theorem hermitianLineCurvature_congr {m n : E → ℝ} {x : E} (h : m =ᶠ[𝓝 x] n) :
    hermitianLineCurvature m x = hermitianLineCurvature n x :=
  conjugatePotentialCurvature_congr (h.mono fun _ hY => congrArg Real.log hY)

/-- Tensor product of Hermitian metrics adds their curvature forms. -/
theorem hermitianLineCurvature_mul {m n : E → ℝ} {x : E}
    (hm : ContDiffAt ℝ 2 m x) (hn : ContDiffAt ℝ 2 n x) (hm₀ : 0 < m x) (hn₀ : 0 < n x) :
    hermitianLineCurvature (fun y => m y * n y) x = hermitianLineCurvature m x + hermitianLineCurvature n x := by
  have hM : ∀ᶠ y in 𝓝 x, m y ≠ 0 :=
    hm.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hm₀.ne')
  have hN : ∀ᶠ y in 𝓝 x, n y ≠ 0 :=
    hn.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hn₀.ne')
  have hEq : (fun y => Real.log (m y * n y)) =ᶠ[𝓝 x] fun y => Real.log (m y) + Real.log (n y) := by
    filter_upwards [hM, hN] with y hy hz
    exact Real.log_mul hy hz
  exact (conjugatePotentialCurvature_congr hEq).trans
    (extDeriv_complexPotentialOneForm_add (hm.log hm₀.ne') (hn.log hn₀.ne'))

/-- Integer tensor powers multiply curvature by their exponent. -/
theorem hermitianLineCurvature_zpow {m : E → ℝ} {x : E}
    (hm : ContDiffAt ℝ 2 m x) (hm₀ : 0 < m x) (n : ℤ) :
    hermitianLineCurvature (fun y => m y ^ n) x = (n : ℝ) • hermitianLineCurvature m x := by
  have hEq : (fun y => Real.log (m y ^ n)) = fun y => (n : ℝ) * Real.log (m y) := by
    funext y
    exact Real.log_zpow (m y) n
  unfold hermitianLineCurvature
  rw [hEq]
  exact extDeriv_complexPotentialOneForm_const_mul (n : ℝ) (hm.log hm₀.ne')

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonvanishing holomorphic line frame change contributes no curvature,
so the local curvature is the pullback by the holomorphic coordinate map. -/
theorem hermitianLineCurvature_pullback {q : E → ℝ} {m : F → ℝ} {T : E → F} {g : E → ℂ} {x : E}
    (hT : AnalyticAt ℂ T x) (hm : ContDiffAt ℝ 2 m (T x)) (hm₀ : 0 < m (T x))
    (hg : AnalyticAt ℂ g x) (hg₀ : g x ≠ 0)
    (hFrame : q =ᶠ[𝓝 x] fun y => m (T y) * Complex.normSq (g y)) :
    hermitianLineCurvature q x = (hermitianLineCurvature m (T x)).compContinuousLinearMap (fderiv ℝ T x) := by
  have hTR : ContDiffAt ℝ 2 T x := (hT.contDiffAt : ContDiffAt ℂ 2 T x).restrict_scalars ℝ
  have hEq := hFrame.mono fun _ hy => congrArg Real.log hy
  have h := hermitianCurvature_eq_of_holomorphic_frame_change (m := m ∘ T) (g := g)
    (hm.comp x hTR) hm₀ hg hg₀
  exact (conjugatePotentialCurvature_congr hEq).trans
    (h.trans (extDeriv_complexPotentialOneForm_comp_of_holomorphic (hm.log hm₀.ne') hT))

end

end Uniruledness.AbelianCover
