import Uniruledness.AbelianCover.MorseCompactPerturbation

/-! Chart nondegeneracy of a manifold critical point does not
depend on the chart chosen to verify it. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev J (n : ℕ) := 𝓘(ℝ, V n)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M] [IsManifold (J n) ∞ M]

private theorem contDiffAt_comp_chart_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} {p x : M} (hx : x ∈ (chartAt (V n) p).source)
    (hf : ContMDiffAt (J n) 𝓘(ℝ, E) ∞ f x) :
    ContDiffAt ℝ 2 (f ∘ (chartAt (V n) p).symm) (chartAt (V n) p x) := by
  let c := chartAt (V n) p
  have hg : ContMDiffAt (J n) (J n) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hf' : ContMDiffAt (J n) 𝓘(ℝ, E) ∞ f (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (contMDiffAt_iff_contDiffAt.mp (hf'.comp (c x) hg)).of_le (by simp)

private theorem chartTransition_eventually_maps_overlap {p q x : M}
    (hp : x ∈ (chartAt (V n) p).source) (hq : x ∈ (chartAt (V n) q).source) :
    ∀ᶠ z in 𝓝 (chartAt (V n) q x),
      z ∈ (chartAt (V n) q).target ∧ (chartAt (V n) q).symm z ∈ (chartAt (V n) p).source := by
  let c := chartAt (V n) p
  let d := chartAt (V n) q
  have hh := d.open_target.mem_nhds (d.map_source hq)
  have hCont := d.continuousOn_symm.continuousAt hh
  have hIn : d.symm (d x) ∈ c.source := by rwa [d.left_inv hq]
  exact (show ∀ᶠ z in 𝓝 (d x), z ∈ d.target from hh).and (hCont (c.open_source.mem_nhds hIn))

/-- If a smooth height has a nondegenerate critical point in one
chart, every other chart through the point gives a nondegenerate
Hessian whenever its differential vanishes. -/
theorem chartCriticalPointsNondegenerate_at_singleton_iff
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {p q x : M} (hp : x ∈ (chartAt (V n) p).source) (hq : x ∈ (chartAt (V n) q).source) :
    chartCriticalPointsNondegenerate (n := n) f p {x} ↔
      chartCriticalPointsNondegenerate (n := n) f q {x} := by
  have transfer (p q : M) (hp : x ∈ (chartAt (V n) p).source) (hq : x ∈ (chartAt (V n) q).source)
      (h : chartCriticalPointsNondegenerate (n := n) f p {x}) :
      chartCriticalPointsNondegenerate (n := n) f q {x} := by
    intro y hy
    have hyx : y = x := hy
    subst y
    let c := chartAt (V n) p
    let d := chartAt (V n) q
    let u := c x
    let v := d x
    let a := f ∘ c.symm
    let b := f ∘ d.symm
    let e := c ∘ d.symm
    let e' := d ∘ c.symm
    change fderiv ℝ b v = 0 → IsUnit (morseHessianMatrix b v).det
    intro hb
    have hev : e v = u := congrArg c (d.left_inv hq)
    have heu : e' u = v := congrArg d (c.left_inv hp)
    have hC : ContDiffAt ℝ 2 a u := contDiffAt_comp_chart_symm hp hf.contMDiffAt
    have hD : ContDiffAt ℝ 2 b v := contDiffAt_comp_chart_symm hq hf.contMDiffAt
    have hE : ContDiffAt ℝ 2 e v :=
      contDiffAt_comp_chart_symm hq (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp))
    have hE' : ContDiffAt ℝ 2 e' u :=
      contDiffAt_comp_chart_symm hp (contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hq))
    have hEqP : a =ᶠ[𝓝 u] b ∘ e' := by
      filter_upwards [chartTransition_eventually_maps_overlap hq hp] with z hz
      change f (c.symm z) = f (d.symm (d (c.symm z)))
      rw [d.left_inv hz.2]
    have hEqQ : b =ᶠ[𝓝 v] a ∘ e := by
      filter_upwards [chartTransition_eventually_maps_overlap hp hq] with z hz
      change f (d.symm z) = f (c.symm (c (d.symm z)))
      rw [c.left_inv hz.2]
    have hInv : e' ∘ e =ᶠ[𝓝 v] id := by
      filter_upwards [chartTransition_eventually_maps_overlap hp hq] with z hz
      change d (c.symm (c (d.symm z))) = z
      rw [c.left_inv hz.2, d.right_inv hz.1]
    have ha : fderiv ℝ a u = 0 := by
      have hB : DifferentiableAt ℝ b (e' u) := heu.symm ▸ hD.differentiableAt (by norm_num)
      have hB₀ : fderiv ℝ b (e' u) = 0 := heu.symm ▸ hb
      rw [hEqP.fderiv_eq, fderiv_comp u hB (hE'.differentiableAt (by norm_num)), hB₀]
      simp
    have hDet : IsUnit (fderiv ℝ e v).det := by
      have hE₀ : DifferentiableAt ℝ e' (e v) := hev.symm ▸ hE'.differentiableAt (by norm_num)
      have heq := hInv.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp v hE₀ (hE.differentiableAt (by norm_num)), fderiv_id] at heq
      have heq' := congrArg ContinuousLinearMap.det heq
      change LinearMap.det ((fderiv ℝ e' (e v)).toLinearMap.comp (fderiv ℝ e v).toLinearMap) =
        LinearMap.det (LinearMap.id : V n →ₗ[ℝ] V n) at heq'
      rw [LinearMap.det_comp, LinearMap.det_id] at heq'
      apply isUnit_iff_ne_zero.mpr
      intro hzero
      change LinearMap.det (fderiv ℝ e v).toLinearMap = 0 at hzero
      rw [hzero, mul_zero] at heq'
      exact zero_ne_one heq'
    have hC' : ContDiffAt ℝ 2 a (e v) := hev.symm ▸ hC
    have ha' : fderiv ℝ a (e v) = 0 := hev.symm ▸ ha
    have hA : IsUnit (morseHessianMatrix a (e v)).det := hev.symm ▸ h x (mem_singleton x) ha
    exact (morseHessianMatrix_congr_of_eventuallyEq hEqQ).symm ▸
      (isUnit_morseHessianMatrix_comp_iff hC' hE ha' hDet).mpr hA
  exact ⟨transfer p q hp hq, transfer q p hq hp⟩

/-- A smooth compact perturbation can be checked in the preferred
chart at each point of the compact set. -/
theorem exists_smooth_morse_perturbation_in_preferred_charts
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {K G : Set M} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ g : M → ℝ, ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ g ∧ EqOn g f Gᶜ ∧
      ∀ x ∈ K, chartCriticalPointsNondegenerate (n := n) g x {x} := by
  obtain ⟨g, hg, hEq, hNondeg⟩ := exists_smooth_morse_perturbation_on_compact_subset hf hK hG hKG
  refine ⟨g, hg, hEq, fun x hx => ?_⟩
  obtain ⟨p, hp, hMorse⟩ := hNondeg x hx
  exact (chartCriticalPointsNondegenerate_at_singleton_iff hg hp (mem_chart_source _ _)).mp hMorse

end

end Uniruledness.AbelianCover
