import Uniruledness.AbelianCover.NormalizeCompactGradientLikeFlow
import Uniruledness.AbelianCover.SplicedFlowCollarTransport
import Uniruledness.AbelianCover.GradientOrbitLimitTransport

/-! A global ambient diffeomorphism transports the specified
native orbits between two regular levels. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]

set_option maxHeartbeats 10700000 in
/-- Transport a regular level by an ambient diffeomorphism whose
restriction to that level follows the caller's gradient-like flow. -/
theorem exists_compactRegularBand_ambientDiffeomorph_following_native_flow
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    {l a b u : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    {d : ℕ} (A₀ : RegularLevelAtlas (I := I) f a d) [Nonempty {x : M // f x = a}] :
    ∃ D : M ≃ₘ^∞⟮J (I → ℝ), J (I → ℝ)⟯ M,
      (∀ x, f x = a ↔ f (D x) = b) ∧
      ∀ x, f x = a → ∃ t : ℝ, D x = A.flow (x, t) := by
  obtain ⟨B, scale, _, _, hField, hUnit⟩ :=
    exists_rescaled_gradientLikeFlow_unit_on_compact f hf A hK hPos
  have hUnit' (x : M) (hx : f x ∈ Ioo l u) : mfderiv (J (I → ℝ)) R f x (B.field x) = (1 : ℝ) :=
    hUnit x (Ioo_subset_Icc_self hx)
  let D : M ≃ₘ^∞⟮J (I → ℝ), J (I → ℝ)⟯ M := {
    toFun := fun x => B.flow (x, b - a)
    invFun := fun y => B.flow (y, a - b)
    left_inv := fun x => by
      change B.flow (B.flow (x, b - a), a - b) = x
      rw [← B.flow_add, show b - a + (a - b) = 0 by ring, B.flow_zero]
    right_inv := fun y => by
      change B.flow (B.flow (y, a - b), b - a) = y
      rw [← B.flow_add, show a - b + (b - a) = 0 by ring, B.flow_zero]
    contMDiff_toFun := B.smooth_flow.comp (contMDiff_id.prodMk contMDiff_const)
    contMDiff_invFun := B.smooth_flow.comp (contMDiff_id.prodMk contMDiff_const) }
  let H := regularBandLevelHomeomorph f hf B.field B.flow B.smooth_flow B.flow_zero
    B.integral_curve B.flow_add ha hb hUnit'
  have hEnd (x : M) : f x = a ↔ f (D x) = b := by
    refine ⟨fun hx => (H ⟨x, hx⟩).property, fun hx => ?_⟩
    have h := (H.symm ⟨D x, hx⟩).property
    change f (D.symm (D x)) = a at h
    rwa [D.symm_apply_apply] at h
  refine ⟨D, hEnd, fun x hx => ?_⟩
  let P : OpenPartialHomeomorph M M := OpenPartialHomeomorph.refl M
  have hP : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P P.source := contMDiffOn_id
  have hP' : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P.symm P.target := contMDiffOn_id
  have hPosB (x : M) (hx : f x ∈ Icc l u) : (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (B.field x) := by
    rw [hUnit x hx]
    exact zero_lt_one
  have hLift (y : M) (hy : f y ∈ Ioo l u) :
      ((show ℝ from mfderiv (J (I → ℝ)) R f y (B.field y)))⁻¹ • B.field y =
        ((show ℝ from mfderiv (J (I → ℝ)) R f y (openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field y)))⁻¹ •
          openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field y := by
    have hPush : openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field y = A.field y := by
      change mfderiv (J (I → ℝ)) (J (I → ℝ)) id y (A.field y) = A.field y
      rw [mfderiv_id]
      rfl
    let σ : ℝ := mfderiv (J (I → ℝ)) R f y (A.field y)
    have hMul : scale y * σ = 1 := by
      have h := hUnit' y hy
      rw [hField, map_smul] at h
      exact h
    have hscale : scale y = σ⁻¹ := (eq_div_iff (hPos y (Ioo_subset_Icc_self hy)).ne').mpr hMul |>.trans (one_div _)
    have hOne : (show ℝ from mfderiv (J (I → ℝ)) R f y (B.field y)) = (1 : ℝ) := hUnit' y hy
    have hPush' : (mfderiv (J (I → ℝ)) R f y
        (openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field y) : ℝ) = σ := by rw [hPush]
    rw [hOne, hPush', hPush]
    let v : I → ℝ := B.field y
    let w : I → ℝ := A.field y
    change (1 : ℝ)⁻¹ • v = σ⁻¹ • w
    have hv : v = scale y • w := hField y
    rw [inv_one, one_smul, hv, hscale]
  obtain ⟨s, t, hs, ht⟩ :=
    exists_splicedFlow_collar_transport f f hf hf A B P hP hP' ha (subset_univ _) (subset_univ _)
      (fun _ _ => rfl) hK hK hPos hPosB A₀ hLift ⟨x, hx⟩ hb
  have ht' : B.flow (x, t) = A.flow (x, s) := ht
  have hEnd' : f (B.flow (x, b - a)) = b := (hEnd x).mp hx
  have hT' : f (B.flow (x, t)) = b := (congrArg f ht').trans hs
  have hTime := eq_orbit_times_of_same_regular_height f hf B.field B.flow B.integral_curve B.nonnegative_height
    (fun y hy => hPosB y (hy.symm ▸ Ioo_subset_Icc_self hb)) x hT' hEnd'
  refine ⟨s, ?_⟩
  change B.flow (x, b - a) = A.flow (x, s)
  exact hTime ▸ ht'

end

end Uniruledness.AbelianCover
