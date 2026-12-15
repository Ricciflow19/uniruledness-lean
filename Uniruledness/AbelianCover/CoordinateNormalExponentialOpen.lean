import Uniruledness.AbelianCover.CoordinateNormalExponential
import Uniruledness.AbelianCover.NormedLocalDiffeomorph

/-! Smooth normal exponential charts on an open set around the zero section. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
  {P N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

private abbrev V (I : Type*) := I → ℝ

set_option maxHeartbeats 1600000 in
/-- The normalized endpoint map of smooth transverse initial data is a
smooth open chart near the zero section, with a smooth local inverse
and controlled geodesic trajectories. -/
theorem exists_coordinateNormalExponential_openChart
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (s : P → V I) (ν : P → N →L[ℝ] V I) (p : P) (hsU : s p ∈ U)
    (hDet : IsUnit (g (s p)).det) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U)
    (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s q) (hν : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ ν q)
    (S : P →L[ℝ] V I) (hS : HasFDerivAt s S p)
    (L : (P × N) ≃L[ℝ] V I) (hL : ∀ a : P × N, L a = S a.1 + ν p a.2) :
    ∃ X : V I × V I → V I, ∃ e : OpenPartialHomeomorph (P × N) (V I),
      (p, 0) ∈ e.source ∧ e (p, 0) = s p ∧ (e : P × N → V I) = (fun a => X (s a.1, ν a.1 a.2)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (V I) (V I) + ContinuousLinearMap.snd ℝ (V I) (V I)) (s p, 0) ∧
      (∀ᶠ y in 𝓝 (s p), X (y, 0) = y) ∧
      ∀ᶠ y in 𝓝 (s p), coordinateGeodesicEndpointsStayNear g X y 1 := by
  obtain ⟨X, hX, hZero, hDX, hStay⟩ := exists_coordinateExponentialMap_with_trajectory_control g hU (s p) hsU hDet hg
  let a₀ : P × N := (p, 0)
  let F (a : P × N) := (s a.1, ν a.1 a.2)
  have hF₀ : F a₀ = (s p, 0) := by simp [F, a₀]
  have hProj : Tendsto (Prod.fst : P × N → P) (𝓝 a₀) (𝓝 p) := continuous_fst.continuousAt
  have hF : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ F a := by
    filter_upwards [hProj.eventually hs, hProj.eventually hν] with a ha hb
    exact (ha.comp a contDiffAt_fst).prodMk ((hb.comp a contDiffAt_fst).clm_apply contDiffAt_snd)
  have hνF := hν.self_of_nhds.comp a₀ (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : P × N → P) a₀)
  have hV : HasFDerivAt (fun a : P × N => ν a.1 a.2)
      ((ν p).comp (ContinuousLinearMap.snd ℝ P N)) a₀ := by
    have h := (hνF.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_snd : HasFDerivAt (Prod.snd : P × N → N) (ContinuousLinearMap.snd ℝ P N) a₀)
    have hFlip : (fderiv ℝ (ν ∘ Prod.fst) a₀).flip 0 = 0 := by
      exact ContinuousLinearMap.ext fun w => by simp only [ContinuousLinearMap.flip_apply, map_zero, zero_apply]
    change HasFDerivAt _ (((ν p).comp (ContinuousLinearMap.snd ℝ P N)) +
      (fderiv ℝ (ν ∘ Prod.fst) a₀).flip 0) a₀ at h
    rwa [hFlip, add_zero] at h
  let DL := (S.comp (ContinuousLinearMap.fst ℝ P N)).prod ((ν p).comp (ContinuousLinearMap.snd ℝ P N))
  have hFDer : HasFDerivAt F DL a₀ := (hS.comp a₀ hasFDerivAt_fst).prodMk hV
  have hJ : HasFDerivAt (X ∘ F) (L : P × N →L[ℝ] V I) a₀ := by
    have hLin : (ContinuousLinearMap.fst ℝ (V I) (V I) + ContinuousLinearMap.snd ℝ (V I) (V I)).comp DL =
        (L : P × N →L[ℝ] V I) := ContinuousLinearMap.ext fun a => (hL a).symm
    rw [← hLin]
    have h := hDX
    rw [← hF₀] at h
    exact h.comp a₀ hFDer
  have hT : Tendsto F (𝓝 a₀) (𝓝 (s p, 0)) := hF₀ ▸ hF.self_of_nhds.continuousAt.tendsto
  have hSmooth : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (X ∘ F) a :=
    (hF.and (hT.eventually hX)).mono fun a ha => ha.2.comp a ha.1
  obtain ⟨e, he, hE, hEsm, hEinv⟩ := exists_normed_openLocalDiffeomorph (X ∘ F) a₀ L hSmooth hJ
  have hAt : e a₀ = s p := by rw [hE, Function.comp_apply, hF₀]; exact hZero.self_of_nhds
  exact ⟨X, e, he, hAt, hE, hEsm, hEinv, hDX, hZero, hStay⟩

end

end Uniruledness.AbelianCover
