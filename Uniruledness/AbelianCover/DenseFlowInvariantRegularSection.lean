import Uniruledness.AbelianCover.SmoothTransverseFlowHeight

/-! A flow-invariant set accumulating at a regular level
is dense on that level. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 6300000 in
/-- If an invariant set meets every ambient neighborhood
of a transverse level, it meets every nonempty relatively
open part of that level. -/
theorem exists_point_in_open_regular_level_of_flow_invariant_avoidance
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := Model D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (W x))
    {b : ℝ} (hSlope : ∀ x, f x = b → (0 : ℝ) < mfderiv (Model D) R f x (W x))
    {S : Set M} (hInv : ∀ x ∈ S, ∀ t, Φ (x, t) ∈ S)
    (hAcc : ∀ x, f x = b → ∀ V : Set M, IsOpen V → x ∈ V → (V ∩ S).Nonempty)
    {A : Set {x : M // f x = b}} (hA : IsOpen A) (hAN : A.Nonempty) :
    ∃ x ∈ A, x.val ∈ S := by
  obtain ⟨hDom, τ, hτ, hHit, _⟩ :=
    exists_smooth_transverse_flow_height_time f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  let O : Opens M :=
    ⟨(fun x => (x, b)) ⁻¹' transverseFlowHeightDomain f W Φ,
      hDom.preimage (continuous_id.prodMk continuous_const)⟩
  let j (x : O) : M × ℝ := (x.val, b)
  have hj : Continuous j := continuous_subtype_val.prodMk continuous_const
  have hJ (x : O) := hHit (j x) x.property
  let P (x : O) : {x : M // f x = b} := ⟨Φ (x.val, τ (j x)), (hJ x).1⟩
  have hP : Continuous P := (hΦ.continuous.comp (continuous_subtype_val.prodMk
    (hτ.continuousOn.comp_continuous hj (fun x => x.property)))).subtype_mk _
  obtain ⟨x, hx⟩ := hAN
  have hV : f (Φ (x.val, 0)) = b := (congrArg f (hZero x.val)).trans x.property
  let xO : O := ⟨x.val, ⟨0, hV, hSlope _ hV⟩⟩
  have hTime : τ (j xO) = 0 := ((hJ xO).2.2 0 hV).symm
  have hAt : P xO = x := by
    apply Subtype.ext
    change Φ (x.val, τ (j xO)) = x.val
    rw [hTime, hZero]
  let V := Subtype.val '' (P ⁻¹' A)
  have hOpen : IsOpen V := O.isOpenEmbedding'.isOpenMap _ (hA.preimage hP)
  have hxA : xO ∈ P ⁻¹' A := by change P xO ∈ A; rwa [hAt]
  obtain ⟨y, ⟨yO, hyA, rfl⟩, hy⟩ :=
    hAcc x.val x.property V hOpen ⟨xO, hxA, rfl⟩
  exact ⟨P yO, hyA, hInv yO.val hy (τ (j yO))⟩

end

end Uniruledness.AbelianCover
