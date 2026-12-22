import Uniruledness.AbelianCover.MorseGradientStableDisks
import Mathlib.Analysis.Calculus.MeanValue

/-! If an ambient trajectory remains in a matching Morse
chart, its entire coordinate trajectory on that interval is
the explicit quadratic one. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

private theorem eq_exp_smul_of_hasDerivAt_const_smul
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : ℝ → D) {k : ℝ} {S : Set ℝ} (hS : Convex ℝ S) (h₀ : 0 ∈ S)
    (hDer : ∀ t ∈ S, HasDerivAt g (k • g t) t) {t : ℝ} (ht : t ∈ S) :
    g t = Real.exp (k * t) • g 0 := by
  let G (s : ℝ) := Real.exp (-k * s) • g s
  have hG (s : ℝ) (hs : s ∈ S) : HasDerivAt G 0 s := by
    have hLin : HasDerivAt (fun w : ℝ => -k * w) (-k) s := by
      have h := (hasDerivAt_id s).const_mul (-k)
      rw [mul_one] at h
      exact h
    have hExp := (Real.hasDerivAt_exp (-k * s)).comp s hLin
    have hD := hExp.smul (hDer s hs)
    change HasDerivAt G (Real.exp (-k * s) • (k • g s) +
      (Real.exp (-k * s) * -k) • g s) s at hD
    rwa [smul_smul, mul_neg, neg_smul, add_neg_cancel] at hD
  have hLip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := G) (f' := fun _ => (0 : ℝ →L[ℝ] D)) (C := 0)
    (fun s hs => by
      have h := (hG s hs).hasFDerivAt.hasFDerivWithinAt (s := S)
      change HasFDerivWithinAt G ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : D)) S s at h
      rwa [ContinuousLinearMap.smulRight_zero] at h)
    (fun _ _ => by simp) hS h₀ ht
  have hEq : G t = G 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa only [zero_mul] using hLip) (norm_nonneg _)))
  have hEq' : Real.exp (-(k * t)) • g t = g 0 := by simpa [G, neg_mul] using hEq
  have hRecover := congrArg (fun v => Real.exp (k * t) • v) hEq'
  simpa only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] using hRecover

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

set_option maxHeartbeats 4300000 in
/-- The ambient orbit in matching Morse coordinates has the
quadratic model's derivative at any time spent in the matching
open subchart. -/
theorem hasDerivAt_morseGradientFlow_in_chart
    (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (x : M) (t : ℝ) (ht : Φ (x, t) ∈ U) :
    HasDerivAt (fun s => c (Φ (x, s))) (quadraticMorseGradientField (c (Φ (x, t)))) t := by
  let y := Φ (x, t)
  let z := c y
  have hy : y ∈ c.source := hUS ht
  let O := c '' U
  have hO : IsOpen O := by
    rw [show O = c '' (c.source ∩ U) from congrArg (fun S => c '' S) (inter_eq_right.mpr hUS).symm]
    exact c.isOpen_image_source_inter hU
  have hzO : z ∈ O := mem_image_of_mem c ht
  have hOT {v : E × V} (hv : v ∈ O) : v ∈ c.target ∧ c.symm v ∈ U := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨c.map_source (hUS hw), (c.left_inv (hUS hw)).symm ▸ hw⟩
  have hQuad : ContinuousAt (fun s => quadraticMorseGradientFlow s z) 0 :=
    (hasDerivAt_quadraticMorseGradientFlow z 0).continuousAt
  have hNear : (fun s => quadraticMorseGradientFlow s z) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hQuad.preimage_mem_nhds (hO.mem_nhds (by simpa using hzO))
  obtain ⟨ε, hε, hIn⟩ := Metric.mem_nhds_iff.mp hNear
  have hBall {s : ℝ} (hs : s ∈ Ioo (-ε) ε) : s ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact hs
  have hDom (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
      quadraticMorseGradientFlow s z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow s z) ∈ U :=
    hOT (hIn (hBall hs))
  have hEq (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : c (Φ (y, s)) = quadraticMorseGradientFlow s z := by
    have he := @hModel z (-ε) ε ⟨neg_lt_zero.mpr hε, hε⟩ hDom s hs
    rw [show Φ (y, s) = Φ (c.symm z, s) from congrArg (fun u => Φ (u, s)) (c.left_inv hy).symm,
      he, c.right_inv (hDom s hs).1]
  have hLin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hD : HasDerivAt (fun s => quadraticMorseGradientFlow s z) (quadraticMorseGradientField z) 0 := by
    simpa only [quadraticMorseGradientFlow_zero] using hasDerivAt_quadraticMorseGradientFlow z 0
  have hShift : HasDerivAt (fun s => quadraticMorseGradientFlow (s - t) z)
      (quadraticMorseGradientField z) t := by
    have h := HasDerivAt.scomp_of_eq (h := fun s : ℝ => s - t) t hD hLin (sub_self t).symm
    simpa only [one_smul, Function.comp_def] using h
  apply hShift.congr_of_eventuallyEq
  have hMem : (fun s : ℝ => s - t) ⁻¹' Ioo (-ε) ε ∈ 𝓝 t :=
    hLin.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simp [hε]))
  filter_upwards [hMem] with s hs
  have he : Φ (x, s) = Φ (y, s - t) := by
    rw [← hAdd, show t + (s - t) = s by ring]
  rw [he, hEq (s - t) hs]

/-- Exact quadratic trajectories on a convex time interval
whenever the actual orbit stays inside the matching chart. -/
theorem morseGradientFlow_chart_eq_quadratic_of_stays
    (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (x : M) {S : Set ℝ} (hS : Convex ℝ S) (h₀ : 0 ∈ S)
    (hStay : ∀ t ∈ S, Φ (x, t) ∈ U) :
    ∀ t ∈ S, c (Φ (x, t)) = quadraticMorseGradientFlow t (c x) := by
  let g (t : ℝ) := c (Φ (x, t))
  have hN (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun s => (g s).1) ((-1 : ℝ) • (g t).1) t := by
    have h := (ContinuousLinearMap.fst ℝ E V).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_morseGradientFlow_in_chart c Φ hAdd hU hUS hModel x t (hStay t ht))
    change HasDerivAt (fun s => (g s).1) (-(g t).1) t at h
    rw [neg_one_smul]
    exact h
  have hP (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun s => (g s).2) ((1 : ℝ) • (g t).2) t := by
    have h := (ContinuousLinearMap.snd ℝ E V).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_morseGradientFlow_in_chart c Φ hAdd hU hUS hModel x t (hStay t ht))
    change HasDerivAt (fun s => (g s).2) (g t).2 t at h
    rw [one_smul]
    exact h
  intro t ht
  have he₁ := eq_exp_smul_of_hasDerivAt_const_smul (fun s => (g s).1) hS h₀ hN ht
  have he₂ := eq_exp_smul_of_hasDerivAt_const_smul (fun s => (g s).2) hS h₀ hP ht
  apply Prod.ext
  · simpa [g, hZero, quadraticMorseGradientFlow] using he₁
  · simpa [g, hZero, quadraticMorseGradientFlow] using he₂

end

end Uniruledness.AbelianCover
