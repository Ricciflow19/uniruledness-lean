import Uniruledness.AbelianCover.CoordinateGeodesicGaussPullback

/-! A local family of unit normal geodesics and its radial metric identities. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup P] [NormedSpace ℝ P]

private abbrev V (I : Type*) := I → ℝ

set_option maxHeartbeats 1600000 in
/-- Smooth unit normal initial data produce a smooth local geodesic variation.
The position pullback has unit radial coefficient and zero mixed coefficients. -/
theorem exists_coordinateUnitNormalGeodesicVariation
    (g : V I → Matrix I I ℝ) {W : Set (V I)} (hW : IsOpen W)
    (s n : P → V I) (p₀ : P) (hp₀ : s p₀ ∈ W) (hDet : IsUnit (g (s p₀)).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) W)
    (hSymm : ∀ y ∈ W, ∀ i j, g y i j = g y j i)
    (hs : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ s p)
    (hn : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ n p)
    (hNormal : ∀ᶠ p in 𝓝 p₀, n p ⬝ᵥ (g (s p) *ᵥ n p) = 1 ∧
      ∀ w : P, n p ⬝ᵥ (g (s p) *ᵥ fderiv ℝ s p w) = 0) :
    ∃ (U : Set P) (ε : ℝ) (Ψ : ℝ × P → V I × V I), IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧
      (∀ p ∈ U, Ψ (0, p) = (s p, n p)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ p ∈ U,
        ContDiffAt ℝ ∞ Ψ (t, p) ∧
        HasDerivAt (fun u => Ψ (u, p)) (coordinateGeodesicVectorField g (Ψ (t, p))) t ∧
        (Ψ (t, p)).1 ∈ W ∧
        coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p) (1, 0) (1, 0) = 1 ∧
        ∀ w : P, coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p) (1, 0) (0, w) = 0 := by
  obtain ⟨Φ, hΦ, hOde⟩ := coordinateGeodesicVectorField_exists_joint_flow_eventually_contDiffAt
    g hW (s p₀) (n p₀) hp₀ hDet hg
  let z₀ : ℝ × P := (0, p₀)
  let i : ℝ × P → (V I × V I) × ℝ := fun z => ((s z.2, n z.2), z.1)
  let Ψ := Φ ∘ i
  have hSnd : Tendsto (Prod.snd : ℝ × P → P) (𝓝 z₀) (𝓝 p₀) := continuous_snd.continuousAt
  have hi : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ i z := by
    filter_upwards [hSnd.eventually hs, hSnd.eventually hn] with z hz hw
    exact ((hz.comp z contDiffAt_snd).prodMk (hw.comp z contDiffAt_snd)).prodMk contDiffAt_fst
  have hiT : Tendsto i (𝓝 z₀) (𝓝 ((s p₀, n p₀), 0)) := hi.self_of_nhds.continuousAt
  have hΨ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ Ψ z := by
    filter_upwards [hi, hiT.eventually hΦ] with z hz hΦz
    exact hΦz.comp z hz
  rw [← nhds_prod_eq] at hOde
  have hEquation : ∀ᶠ z in 𝓝 z₀, Ψ (0, z.2) = (s z.2, n z.2) ∧
      HasDerivAt (fun u => Ψ (u, z.2)) (coordinateGeodesicVectorField g (Ψ z)) z.1 :=
    hiT.eventually hOde
  have hΨ₀ : (Ψ z₀).1 = s p₀ := congrArg Prod.fst hEquation.self_of_nhds.1
  have hDetNear : ∀ᶠ y in 𝓝 (s p₀), (g y).det ≠ 0 :=
    (coordinateMatrixDet_contDiffAt (fun a b => (hg a b (s p₀) hp₀).contDiffAt (hW.mem_nhds hp₀))).continuousAt.eventually
      (isOpen_compl_singleton.eventually_mem (isUnit_iff_ne_zero.mp hDet))
  have hPosT : Tendsto (fun z => (Ψ z).1) (𝓝 z₀) (𝓝 (s p₀)) := by
    simpa only [hΨ₀] using hΨ.self_of_nhds.continuousAt.fst.tendsto
  have hNear : ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝 p₀,
      ContDiffAt ℝ ∞ Ψ z ∧ Ψ (0, z.2) = (s z.2, n z.2) ∧
      HasDerivAt (fun u => Ψ (u, z.2)) (coordinateGeodesicVectorField g (Ψ z)) z.1 ∧
      (Ψ z).1 ∈ W ∧ IsUnit (g (Ψ z).1).det ∧
      n z.2 ⬝ᵥ (g (s z.2) *ᵥ n z.2) = 1 ∧
      ∀ w : P, n z.2 ⬝ᵥ (g (s z.2) *ᵥ fderiv ℝ s z.2 w) = 0 := by
    rw [← nhds_prod_eq]
    filter_upwards [hΨ, hEquation, hPosT.eventually (hW.eventually_mem hp₀),
      hPosT.eventually hDetNear, hSnd.eventually hNormal] with z hz he hw hd hn
    exact ⟨hz, he.1, he.2, hw, isUnit_iff_ne_zero.mpr hd, hn⟩
  obtain ⟨T, hT, Q, hQ, hRect⟩ := eventually_prod_iff.mp hNear
  obtain ⟨ε, hε, hTime⟩ := Metric.eventually_nhds_iff.mp hT
  obtain ⟨U, hUQ, hU, hpU⟩ := _root_.eventually_nhds_iff.mp hQ
  have hTime' (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : T t := by
    apply hTime
    simpa only [dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hInit (p : P) (hp : p ∈ U) : Ψ (0, p) = (s p, n p) := (hRect (hTime' 0 h₀) (hUQ p hp)).2.1
  have hGauss := coordinateGeodesicPhase_gauss_of_unit_normal_initial g Ψ s n h₀ hU
    (fun t ht p hp => ((hRect (hTime' t ht) (hUQ p hp)).1).of_le (by simp))
    (fun t ht p hp => (hRect (hTime' t ht) (hUQ p hp)).2.2.1)
    (fun t ht p hp a b => ((hg a b (Ψ (t, p)).1 (hRect (hTime' t ht) (hUQ p hp)).2.2.2.1).contDiffAt
      (hW.mem_nhds (hRect (hTime' t ht) (hUQ p hp)).2.2.2.1)).differentiableAt (by simp))
    (fun t ht p hp => (hRect (hTime' t ht) (hUQ p hp)).2.2.2.2.1)
    (fun t ht p hp => (hW.eventually_mem (hRect (hTime' t ht) (hUQ p hp)).2.2.2.1).mono hSymm)
    hInit (fun p hp => (hRect (hTime' 0 h₀) (hUQ p hp)).2.2.2.2.2)
  refine ⟨U, ε, Ψ, hU, hpU, hε, hInit, fun t ht p hp => ?_⟩
  have h := hRect (hTime' t ht) (hUQ p hp)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, hGauss t ht p hp⟩

end

end Uniruledness.AbelianCover
