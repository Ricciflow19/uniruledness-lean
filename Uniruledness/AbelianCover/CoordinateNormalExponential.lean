import Uniruledness.AbelianCover.CoordinateExponentialMap

/-! A local tubular parametrization using the coordinate exponential map. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

private abbrev V (I : Type*) := I → ℝ

set_option maxHeartbeats 1400000 in
/-- If the tangent derivative of a parametrization and the chosen transverse
frame span the ambient space, their geodesic endpoint map has a smooth local
inverse at the zero section. In particular this applies to a normal frame. -/
theorem exists_coordinateNormalExponential_localInverse_with_trajectory_control
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (s : P → V I) (ν : P → N →L[ℝ] V I) (p : P) (hsU : s p ∈ U)
    (hDet : IsUnit (g (s p)).det) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U)
    (hs : ContDiffAt ℝ ∞ s p) (hν : ContDiffAt ℝ ∞ ν p)
    (S : P →L[ℝ] V I) (hS : HasFDerivAt s S p)
    (L : (P × N) ≃L[ℝ] V I) (hL : ∀ a : P × N, L a = S a.1 + ν p a.2) :
    ∃ X : V I × V I → V I, ∃ e : OpenPartialHomeomorph (P × N) (V I),
      (p, 0) ∈ e.source ∧ e (p, 0) = s p ∧
      (e : P × N → V I) = (fun a => X (s a.1, ν a.1 a.2)) ∧
      ContDiffAt ℝ ∞ e (p, 0) ∧ ContDiffAt ℝ ∞ e.symm (s p) ∧
      HasFDerivAt e (L : P × N →L[ℝ] V I) (p, 0) ∧
      (∀ᶠ y in 𝓝 (s p), X (y, 0) = y) ∧
      ∀ᶠ y in 𝓝 (s p), coordinateGeodesicEndpointsStayNear g X y 1 := by
  obtain ⟨X, hX, hX₀, hXDer, hStay⟩ :=
    exists_coordinateExponentialMap_with_trajectory_control g hU (s p) hsU hDet hg
  let a₀ : P × N := (p, 0)
  let F (a : P × N) := (s a.1, ν a.1 a.2)
  have hF₀ : F a₀ = (s p, 0) := by simp [F, a₀]
  have hνF := hν.comp a₀ (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : P × N → P) a₀)
  have hF : ContDiffAt ℝ ∞ F a₀ :=
    (hs.comp a₀ contDiffAt_fst).prodMk (hνF.clm_apply contDiffAt_snd)
  have hV : HasFDerivAt (fun a : P × N => ν a.1 a.2)
      ((ν p).comp (ContinuousLinearMap.snd ℝ P N)) a₀ := by
    have h := (hνF.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_snd : HasFDerivAt (Prod.snd : P × N → N) (ContinuousLinearMap.snd ℝ P N) a₀)
    have hFlip : (fderiv ℝ (ν ∘ Prod.fst) a₀).flip 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      rw [ContinuousLinearMap.flip_apply, map_zero]
      rfl
    change HasFDerivAt _ (((ν p).comp (ContinuousLinearMap.snd ℝ P N)) +
      (fderiv ℝ (ν ∘ Prod.fst) a₀).flip 0) a₀ at h
    rwa [hFlip, add_zero] at h
  let DL := (S.comp (ContinuousLinearMap.fst ℝ P N)).prod ((ν p).comp (ContinuousLinearMap.snd ℝ P N))
  have hFDer : HasFDerivAt F DL a₀ := (hS.comp a₀ hasFDerivAt_fst).prodMk hV
  have hJ : HasFDerivAt (X ∘ F) (L : P × N →L[ℝ] V I) a₀ := by
    have hLin : (ContinuousLinearMap.fst ℝ (V I) (V I) + ContinuousLinearMap.snd ℝ (V I) (V I)).comp DL =
        (L : P × N →L[ℝ] V I) := by
      apply ContinuousLinearMap.ext
      intro a
      exact (hL a).symm
    rw [← hLin]
    have hDer := hXDer
    rw [← hF₀] at hDer
    exact hDer.comp a₀ hFDer
  have hSmooth : ContDiffAt ℝ ∞ (X ∘ F) a₀ := by
    have h := hX.self_of_nhds
    rw [← hF₀] at h
    exact h.comp a₀ hF
  let e := hSmooth.toOpenPartialHomeomorph (X ∘ F) hJ (by simp)
  have hAt : (X ∘ F) a₀ = s p := by
    rw [Function.comp_apply, hF₀]
    exact hX₀.self_of_nhds
  have hInv : ContDiffAt ℝ ∞ e.symm (s p) := by
    rw [← hAt]
    exact hSmooth.to_localInverse hJ (by simp)
  exact ⟨X, e, hSmooth.mem_toOpenPartialHomeomorph_source hJ (by simp), hAt, rfl, hSmooth, hInv, hJ, hX₀, hStay⟩

theorem exists_coordinateNormalExponential_localInverse
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (s : P → V I) (ν : P → N →L[ℝ] V I) (p : P) (hsU : s p ∈ U)
    (hDet : IsUnit (g (s p)).det) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U)
    (hs : ContDiffAt ℝ ∞ s p) (hν : ContDiffAt ℝ ∞ ν p)
    (S : P →L[ℝ] V I) (hS : HasFDerivAt s S p)
    (L : (P × N) ≃L[ℝ] V I) (hL : ∀ a : P × N, L a = S a.1 + ν p a.2) :
    ∃ X : V I × V I → V I, ∃ e : OpenPartialHomeomorph (P × N) (V I),
      (p, 0) ∈ e.source ∧ e (p, 0) = s p ∧
      (e : P × N → V I) = (fun a => X (s a.1, ν a.1 a.2)) ∧
      ContDiffAt ℝ ∞ e (p, 0) ∧ ContDiffAt ℝ ∞ e.symm (s p) ∧
      HasFDerivAt e (L : P × N →L[ℝ] V I) (p, 0) ∧
      ∀ᶠ a in 𝓝 (p, 0), ∃ α : ℝ → V I × V I,
        α 0 = (s a.1, ν a.1 a.2) ∧ (α 1).1 = e a ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt α (coordinateGeodesicVectorField g (α t)) t := by
  obtain ⟨X, e, he, hAt, hDef, hSmooth, hInv, hDer, _, hStay⟩ :=
    exists_coordinateNormalExponential_localInverse_with_trajectory_control g hU s ν p hsU hDet hg hs hν S hS L hL
  let F (a : P × N) := (s a.1, ν a.1 a.2)
  have hF : ContinuousAt F (p, 0) :=
    (hs.continuousAt.comp continuousAt_fst).prodMk
      ((hν.continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd)
  have hT : Tendsto F (𝓝 (p, (0 : N))) (𝓝 (s p, (0 : V I))) := by
    simpa only [F, map_zero] using hF.tendsto
  refine ⟨X, e, he, hAt, hDef, hSmooth, hInv, hDer, ?_⟩
  filter_upwards [hT.eventually (hStay.self_of_nhds univ univ_mem)] with a ⟨α, hα, hEnd, hOde⟩
  exact ⟨α, hα, hEnd.trans (congrFun hDef a).symm, fun t ht => (hOde t ht).1⟩

end

end Uniruledness.AbelianCover
