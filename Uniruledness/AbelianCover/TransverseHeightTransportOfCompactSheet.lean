import Uniruledness.AbelianCover.SmoothTransverseFlowHeight

/-! A compact embedded part of a connecting sheet can be
transported by the flow across intervening critical heights
as long as its own two crossings are transverse. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ

set_option maxHeartbeats 4600000 in
/-- A compact embedded level section transported along
transverse hits remains embedded. Around each point the
ambient transport is smooth and it preserves orbit limits. -/
theorem exists_closedEmbedding_transverse_orbit_height_transport
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (e : C(X, M)) (hInj : Injective e) {a b : ℝ} (hLevel : ∀ x, f (e x) = a)
    (hSlope : ∀ x, (0 : ℝ) < mfderiv (Model D) R f (e x) (W (e x)))
    (hReach : ∀ x, (e x, b) ∈ transverseFlowHeightDomain f W Φ) :
    ∃ j : C(X, {y : M // f y = b}), IsClosedEmbedding j ∧
      (∀ x, ∃ t, (j x).val = Φ (e x, t)) ∧
      (∀ x p, Tendsto (fun t => Φ (e x, t)) atTop (𝓝 p) →
        Tendsto (fun t => Φ ((j x).val, t)) atTop (𝓝 p)) ∧
      (∀ x p, Tendsto (fun t => Φ (e x, t)) atBot (𝓝 p) →
        Tendsto (fun t => Φ ((j x).val, t)) atBot (𝓝 p)) ∧
      ∃ (S : M → M) (U : Set M), IsOpen U ∧ range e ⊆ U ∧
        ContMDiffOn (Model D) (Model D) ∞ S U ∧ ∀ x, S (e x) = (j x).val := by
  obtain ⟨hDomain, τ, hτ, hHit, hReturn⟩ :=
    exists_smooth_transverse_flow_height_time f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  let K (z : M × ℝ) := Φ (z.1, τ z)
  let S (y : M) := K (y, b)
  let U := (fun y : M => (y, b)) ⁻¹' transverseFlowHeightDomain f W Φ
  have hU : IsOpen U := (continuous_id.prodMk continuous_const).isOpen_preimage _ hDomain
  have hMap : MapsTo (fun y : M => (y, b)) U (transverseFlowHeightDomain f W Φ) := fun _ hy => hy
  have hS : ContMDiffOn (Model D) (Model D) ∞ S U := by
    have hτ' := hτ.comp (contMDiffOn_id.prodMk contMDiffOn_const) hMap
    exact hΦ.comp_contMDiffOn (contMDiffOn_id.prodMk hτ')
  have hSb : ∀ x, f (S (e x)) = b := fun x => (hHit (e x, b) (hReach x)).1
  let j : C(X, {y : M // f y = b}) :=
    ⟨fun x => ⟨S (e x), hSb x⟩, (hS.continuousOn.comp_continuous e.continuous hReach).subtype_mk hSb⟩
  have hInv (x : X) : K ((j x).val, a) = e x := by
    have he := (hReturn (e x, b) (hReach x) (hSlope x)).2
    change K (S (e x), f (e x)) = e x at he
    change K (S (e x), a) = e x
    rwa [hLevel x] at he
  have hJ : Injective j := by
    intro x y he
    apply hInj
    rw [← hInv x, ← hInv y, he]
  refine ⟨j, j.continuous.isClosedEmbedding hJ, fun x => ⟨τ (e x, b), rfl⟩, ?_, ?_,
    S, U, hU, ?_, hS, fun _ => rfl⟩
  · intro x p h
    exact tendsto_atTop_orbit_of_time_shift Φ hAdd h (τ (e x, b))
  · intro x p h
    exact tendsto_atBot_orbit_of_time_shift Φ hAdd h (τ (e x, b))
  · rintro _ ⟨x, hx⟩
    rw [← hx]
    exact hReach x

end

end Uniruledness.AbelianCover
