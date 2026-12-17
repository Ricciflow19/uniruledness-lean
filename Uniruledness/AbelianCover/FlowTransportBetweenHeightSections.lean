import Uniruledness.AbelianCover.SmoothHeightTransport
import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals

/-! Two heights that increase along one flow give smooth
changes of transverse section along that flow. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 5800000 in
/-- If the same smooth flow meets two transverse height
sections in both directions, its first-hit map between them
extends to a smooth partial diffeomorphism of neighborhoods. -/
theorem exists_flow_partial_diffeomorph_between_height_sections
    (f g : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (hg : ContMDiff (Model D) R ∞ g)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := (Model D)) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hfNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hgNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R g y (W y))
    (b c : ℝ)
    (hfSlope : ∀ y, f y = b → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hgSlope : ∀ y, g y = c → (0 : ℝ) < mfderiv (Model D) R g y (W y))
    (hfHit : ∀ y, f y = b → ∃ t, g (Φ (y, t)) = c)
    (hgHit : ∀ y, g y = c → ∃ t, f (Φ (y, t)) = b) :
    ∃ S : OpenPartialHomeomorph M M,
      f ⁻¹' {b} ⊆ S.source ∧ g ⁻¹' {c} ⊆ S.target ∧
      ContMDiffOn (Model D) (Model D) ∞ S S.source ∧ ContMDiffOn (Model D) (Model D) ∞ S.symm S.target ∧
      (∀ y ∈ S.source, g (S y) - c = f y - b ∧ ∃ t, S y = Φ (y, t)) ∧
      ∀ y ∈ S.target, ∃ t, S.symm y = Φ (y, t) := by
  obtain ⟨A, τ, _, hATime, hADomain, hASlope, hAEval⟩ :=
    exists_smoothHeightTransport_of_flow f hf W hW Φ hΦ hZero hFlow hAdd hfNonneg
  obtain ⟨B, σ, _, hBTime, hBDomain, hBSlope, hBEval⟩ :=
    exists_smoothHeightTransport_of_flow g hg W hW Φ hΦ hZero hFlow hAdd hgNonneg
  let P (y : M) := (y, c + (f y - b))
  let Q (y : M) := (y, b + (g y - c))
  have hP : ContMDiff (Model D) ((Model D).prod R) ∞ P := contMDiff_id.prodMk (contMDiff_const.add (hf.sub contMDiff_const))
  have hQ : ContMDiff (Model D) ((Model D).prod R) ∞ Q := contMDiff_id.prodMk (contMDiff_const.add (hg.sub contMDiff_const))
  let U := {y | 0 < A.slope y} ∩ P ⁻¹' B.domain
  let V := {y | 0 < B.slope y} ∩ Q ⁻¹' A.domain
  let F := B.go ∘ P
  let G := A.go ∘ Q
  have hU : IsOpen U := (isOpen_lt continuous_const A.continuous_slope).inter (B.open_domain.preimage hP.continuous)
  have hV : IsOpen V := (isOpen_lt continuous_const B.continuous_slope).inter (A.open_domain.preimage hQ.continuous)
  have hF : ContMDiffOn (Model D) (Model D) ∞ F U := B.smooth_go.comp hP.contMDiffOn inter_subset_right
  have hG : ContMDiffOn (Model D) (Model D) ∞ G V := A.smooth_go.comp hQ.contMDiffOn inter_subset_right
  have hFHeight (y : M) (hy : y ∈ U) : g (F y) - c = f y - b := by
    change g (B.go (P y)) - c = f y - b
    rw [B.height_go _ hy.2]
    dsimp [P]
    ring
  have hGHeight (y : M) (hy : y ∈ V) : f (G y) - b = g y - c := by
    change f (A.go (Q y)) - b = g y - c
    rw [A.height_go _ hy.2]
    dsimp [Q]
    ring
  have hReverse (y : M) (t : ℝ) : Φ (Φ (y, t), -t) = y := by
    rw [← hAdd, add_neg_cancel, hZero]
  have hFMap (y : M) (hy : y ∈ U) : F y ∈ V ∧ G (F y) = y := by
    have hTime : F y = Φ (y, σ (P y)) := hBTime (P y)
    have hBack : Φ (F y, -(σ (P y))) = y := by rw [hTime]; exact hReverse y _
    have hValue : f (Φ (F y, -(σ (P y)))) = (Q (F y)).2 := by
      rw [hBack]
      dsimp only [Q]
      linarith [hFHeight y hy]
    have hHit : Q (F y) ∈ A.domain := by
      rw [hADomain]
      refine ⟨-(σ (P y)), hValue, ?_⟩
      have he : 0 < A.slope (Φ (F y, -(σ (P y)))) := hBack.symm ▸ hy.1
      have hs := congrFun hASlope (Φ (F y, -(σ (P y))))
      exact lt_of_lt_of_eq he hs
    exact ⟨⟨B.slope_go _ hy.2, hHit⟩, (hAEval _ hHit _ hValue).trans hBack⟩
  have hGMap (y : M) (hy : y ∈ V) : G y ∈ U ∧ F (G y) = y := by
    have hTime : G y = Φ (y, τ (Q y)) := hATime (Q y)
    have hBack : Φ (G y, -(τ (Q y))) = y := by rw [hTime]; exact hReverse y _
    have hValue : g (Φ (G y, -(τ (Q y)))) = (P (G y)).2 := by
      rw [hBack]
      dsimp only [P]
      linarith [hGHeight y hy]
    have hHit : P (G y) ∈ B.domain := by
      rw [hBDomain]
      refine ⟨-(τ (Q y)), hValue, ?_⟩
      have he : 0 < B.slope (Φ (G y, -(τ (Q y)))) := hBack.symm ▸ hy.1
      have hs := congrFun hBSlope (Φ (G y, -(τ (Q y))))
      exact lt_of_lt_of_eq he hs
    exact ⟨⟨A.slope_go _ hy.2, hHit⟩, (hBEval _ hHit _ hValue).trans hBack⟩
  let S : OpenPartialHomeomorph M M :=
    { toFun := F
      invFun := G
      source := U
      target := V
      map_source' := fun y hy => (hFMap y hy).1
      map_target' := fun y hy => (hGMap y hy).1
      left_inv' := fun y hy => (hFMap y hy).2
      right_inv' := fun y hy => (hGMap y hy).2
      open_source := hU
      open_target := hV
      continuousOn_toFun := hF.continuousOn
      continuousOn_invFun := hG.continuousOn }
  refine ⟨S, ?_, ?_, hF, hG, fun y hy => ⟨hFHeight y hy, σ (P y), hBTime _⟩,
    fun y _ => ⟨τ (Q y), hATime _⟩⟩
  · intro y hy
    have hb : f y = b := hy
    obtain ⟨t, ht⟩ := hfHit y hb
    refine ⟨by rw [hASlope]; exact hfSlope y hb, ?_⟩
    change P y ∈ B.domain
    rw [hBDomain, show P y = (y, c) by simp [P, hb]]
    exact ⟨t, ht, hgSlope _ ht⟩
  · intro y hy
    have hc : g y = c := hy
    obtain ⟨t, ht⟩ := hgHit y hc
    refine ⟨by rw [hBSlope]; exact hgSlope y hc, ?_⟩
    change Q y ∈ A.domain
    rw [hADomain, show Q y = (y, b) by simp [Q, hc]]
    exact ⟨t, ht, hfSlope _ ht⟩

end

end Uniruledness.AbelianCover
