import Mathlib.Analysis.Analytic.Basic
import Uniruledness.AbelianCover.CoordinateOneFormPoincare
import Uniruledness.AbelianCover.HorizontalPotentialGluing

/-!
# Exactness of a horizontally closed form on a simply connected factor
-/

namespace Uniruledness.AbelianCover

open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

variable {M E F I : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth family of closed one-forms on a simply connected complex atlas
has a jointly smooth family of potentials vanishing at the base point. -/
theorem exists_horizontalAtlasOneFormPotential [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (c : I → OpenPartialHomeomorph M E) (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
    (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    {T : Set F} (hT : IsOpen T) (θ : I → E × F → E →L[ℝ] ℝ)
    (hθ : ∀ i, ContDiffOn ℝ ∞ (θ i) ((c i).target ×ˢ T))
    (hCompat : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → ∀ q ∈ T,
      let C := (c i).symm.trans (c j)
      θ i (x, q) = (θ j (C x, q)).comp ((fderiv ℂ C x).restrictScalars ℝ))
    (hClosed : ∀ i q, q ∈ T → ∀ x ∈ (c i).target, ∀ u v,
      fderiv ℝ (fun z => θ i (z, q)) x u v = fderiv ℝ (fun z => θ i (z, q)) x v u)
    (o : M) :
    ∃ g : M × F → ℝ, (∀ y, g (o, y) = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x : E × F => g ((c i).symm x.1, x.2)) ((c i).target ×ˢ T)) ∧
      ∀ i x, x ∈ (c i).target → ∀ y ∈ T,
        HasFDerivAt (fun z => g ((c i).symm z, y)) (θ i (x, y)) x := by
  classical
  let b (p : M) := c (s p) p
  have hB (p : M) : b p ∈ (c (s p)).target := (c (s p)).map_source (hs p)
  choose r hr hBall using fun p => Metric.isOpen_iff.mp (c (s p)).open_target (b p) (hB p)
  let V (p : M) := ball (b p) (r p)
  let U (p : M) := (c (s p)).source ∩ c (s p) ⁻¹' V p
  have hU (p : M) : IsOpen (U p) := (c (s p)).isOpen_inter_preimage isOpen_ball
  have hCover (p : M) : ∃ q, p ∈ U q := ⟨p, hs p, mem_ball_self (hr p)⟩
  have hLoc (p : M) : ∃ f : E × F → ℝ, ContDiffOn ℝ ∞ f (V p ×ˢ T) ∧
      ∀ q ∈ T, ∀ x ∈ V p, HasFDerivAt (fun z => f (z, q)) (θ (s p) (x, q)) x := by
    refine exists_coordinateHorizontalPotentialOnConvex isOpen_ball hT (convex_ball _ _)
      (mem_ball_self (hr p)) ((hθ (s p)).mono (fun _ hx => ⟨hBall p hx.1, hx.2⟩)) ?_
    exact fun q hq x hx => hClosed (s p) q hq x (hBall p hx)
  choose f hF hD using hLoc
  let ψ (p : M) (q : M × F) := f p (c (s p) q.1, q.2)
  apply exists_gluedHorizontalPotential c U s hs hU hCover hT θ ψ ?_ ?_ o
  · intro i p z hz
    let C := (c i).symm.trans (c (s p))
    have hz' : z.1 ∈ (c i).target ∩ (c i).symm ⁻¹' U p := hz.1
    have hp : (c i).symm z.1 ∈ U p := hz'.2
    have hSource : z.1 ∈ C.source := ⟨hz'.1, hp.1⟩
    have hTarget : C z.1 ∈ V p := hp.2
    have hCR : ContDiffAt ℝ ∞ C z.1 :=
      ((hc i (s p) z.1 hSource).contDiffAt : ContDiffAt ℂ ∞ C z.1).restrict_scalars ℝ
    have hC : ContDiffAt ℝ ∞ (fun w : E × F => (C w.1, w.2)) z :=
      (hCR.comp z contDiffAt_fst).prodMk contDiffAt_snd
    have hzV : (C z.1, z.2) ∈ V p ×ˢ T := ⟨hTarget, hz.2⟩
    have hVal := (hF p).contDiffAt ((isOpen_ball.prod hT).mem_nhds hzV)
    change ContDiffWithinAt ℝ ∞ (f p ∘ fun w : E × F => (C w.1, w.2)) _ z
    exact (hVal.comp z hC).contDiffWithinAt
  · intro i p x hx q hq
    let C := (c i).symm.trans (c (s p))
    have hx' : x ∈ (c i).target ∩ (c i).symm ⁻¹' U p := hx
    have hp : (c i).symm x ∈ U p := hx'.2
    have hSource : x ∈ C.source := ⟨hx'.1, hp.1⟩
    have hTarget : C x ∈ V p := hp.2
    have h := (hD p q hq (C x) hTarget).comp x
      ((hc i (s p) x hSource).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    rw [hCompat i (s p) x hSource q hq]
    exact h

end

end Uniruledness.AbelianCover
