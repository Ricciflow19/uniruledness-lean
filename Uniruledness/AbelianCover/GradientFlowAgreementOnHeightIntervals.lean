import Uniruledness.AbelianCover.FlowInModifiedRegularBand

/-! Changing a gradient-like field inside a height strip
preserves the flow before it enters the strip or after it
leaves the strip. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

/-- A nonnegative height slope makes the height of every
trajectory nondecreasing in time. -/
theorem monotone_height_of_gradientLikeFlow
    (f : M → ℝ) (hf : MDifferentiable (Model E) R f)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) W)
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x)) (x : M) :
    Monotone (fun t => f (Φ (x, t))) := by
  have hDer (t : ℝ) : HasDerivAt (fun s => f (Φ (x, s)))
      (mfderiv (Model E) R f (Φ (x, t)) (W (Φ (x, t)))) t :=
    hasDerivAt_height_along_integralCurve f hf W (hFlow x) t
  refine monotone_of_deriv_nonneg (fun t => (hDer t).differentiableAt) (fun t => ?_)
  rw [(hDer t).deriv]
  exact hNonneg _

/-- Two flows of fields agreeing on an open height interval
agree along any segment of a height-nondecreasing orbit that
starts and ends in that interval. -/
theorem eq_gradientFlows_on_unchanged_height_interval
    (f : M → ℝ) (hf : Continuous f)
    (W V : ∀ x : M, TangentSpace (Model E) x) (Φ Ψ : M × ℝ → M)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) 1
      (fun x => TotalSpace.mk' E x (W x)))
    (hΨ : Continuous Ψ) (hZero : ∀ x, Φ (x, 0) = x) (hZero' : ∀ x, Ψ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) W)
    (hFlow' : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Ψ (x, t)) V)
    {U : Set ℝ} (hU : IsOpen U) (hOrd : OrdConnected U)
    (hMatch : ∀ x, f x ∈ U → V x = W x)
    (x : M) (hMono : Monotone (fun t => f (Ψ (x, t)))) (t : ℝ)
    (hStart : f x ∈ U) (hEnd : f (Ψ (x, t)) ∈ U) :
    Φ (x, t) = Ψ (x, t) := by
  let g (s : ℝ) := f (Ψ (x, s))
  let S := g ⁻¹' U
  have hg : Continuous g := hf.comp (hΨ.comp (continuous_const.prodMk continuous_id))
  have hS : IsOpen S := hU.preimage hg
  have hConn : OrdConnected S := hOrd.preimage_mono hMono
  have h0 : (0 : ℝ) ∈ S := by change f (Ψ (x, 0)) ∈ U; rwa [hZero']
  obtain ⟨a, b, h0I, htI, hSI⟩ :=
    exists_open_interval_of_isOpen_ordConnected hS hConn h0 (show t ∈ S from hEnd)
  have hOn : IsMIntegralCurveOn (I := Model E) (fun s => Ψ (x, s)) W (Ioo a b) := by
    intro s hs
    rw [← hMatch (Ψ (x, s)) (hSI hs)]
    exact (hFlow' x s).hasMFDerivWithinAt
  have hInit : Φ (x, 0) = Ψ (x, 0) := (hZero x).trans (hZero' x).symm
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0I hW
    ((hFlow x).isMIntegralCurveOn _) hOn hInit htI

/-- A finite shift along a flow preserves the forward-limit
condition in both directions. -/
theorem tendsto_atTop_orbit_time_shift_iff (Φ : M × ℝ → M)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (x p : M) (s : ℝ) :
    Tendsto (fun t => Φ (Φ (x, s), t)) atTop (𝓝 p) ↔
    Tendsto (fun t => Φ (x, t)) atTop (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => tendsto_atTop_orbit_of_time_shift Φ hAdd h s⟩
  have hBack : Φ (Φ (x, s), -s) = x := by rw [← hAdd, add_neg_cancel, hZero]
  simpa only [hBack] using tendsto_atTop_orbit_of_time_shift Φ hAdd h (-s)

/-- A finite shift along a flow preserves the backward-limit
condition in both directions. -/
theorem tendsto_atBot_orbit_time_shift_iff (Φ : M × ℝ → M)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (x p : M) (s : ℝ) :
    Tendsto (fun t => Φ (Φ (x, s), t)) atBot (𝓝 p) ↔
    Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => tendsto_atBot_orbit_of_time_shift Φ hAdd h s⟩
  have hBack : Φ (Φ (x, s), -s) = x := by rw [← hAdd, add_neg_cancel, hZero]
  simpa only [hBack] using tendsto_atBot_orbit_of_time_shift Φ hAdd h (-s)

/-- If a modified height flow tends forward to a point below
the strip where the fields differ, its entire orbit is an
orbit of the original flow. -/
theorem eq_gradientFlows_of_forward_limit_below_unchanged_height
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W V : ∀ x : M, TangentSpace (Model E) x) (Φ Ψ : M × ℝ → M)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) 1
      (fun x => TotalSpace.mk' E x (W x)))
    (hΨ : Continuous Ψ) (hZero : ∀ x, Φ (x, 0) = x) (hZero' : ∀ x, Ψ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) W)
    (hFlow' : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Ψ (x, t)) V)
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (V x))
    {a : ℝ} (hMatch : ∀ x, f x < a → V x = W x)
    {x q : M} (hq : f q < a) (hLim : Tendsto (fun t => Ψ (x, t)) atTop (𝓝 q)) :
    ∀ t, Φ (x, t) = Ψ (x, t) := by
  have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) V Ψ hFlow' hNonneg x
  have hBelow (t : ℝ) : f (Ψ (x, t)) < a := by
    refine (?_ : f (Ψ (x, t)) ≤ f q).trans_lt hq
    exact ge_of_tendsto ((hf.continuous.tendsto q).comp hLim)
      ((eventually_ge_atTop t).mono fun s hs => hMono hs)
  intro t
  have hx : f x < a := by simpa only [hZero'] using hBelow 0
  exact eq_gradientFlows_on_unchanged_height_interval f hf.continuous W V Φ Ψ hW hΨ hZero hZero'
    hFlow hFlow' isOpen_Iio ordConnected_Iio hMatch x hMono t hx (hBelow t)


end

end Uniruledness.AbelianCover
