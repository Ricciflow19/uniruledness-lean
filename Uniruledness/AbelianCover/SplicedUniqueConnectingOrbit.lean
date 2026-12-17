import Uniruledness.AbelianCover.SplicedFlowMarkedLimits

/-! A single intersection of the marked limiting sets gives a
single connecting orbit in the assembled Morse band. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M N W : Type} [Fintype I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [TopologicalSpace N] [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]
  [TopologicalSpace W] [ChartedSpace (I → ℝ) W] [IsManifold (J (I → ℝ)) ∞ W]

set_option maxHeartbeats 6500000 in
/-- If the old backward limiting set and the new forward limiting set
have exactly one marked intersection, the spliced flow has precisely
one connecting orbit, up to moving the starting point along it. -/
theorem exists_unique_spliced_connecting_orbit_of_marked_intersection
    {f : M → ℝ} {g : N → ℝ} {F : W → ℝ} {a : ℝ}
    (hF : Continuous F)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    (B : CompactGradientLikeFlow (D := I → ℝ) g)
    (H : CompactGradientLikeFlow (D := I → ℝ) F)
    (P : OpenPartialHomeomorph M W) (D : {x // f x = a} → N)
    (hSource : ∀ x : {x // f x = a}, x.val ∈ P.source)
    (hTarget : F ⁻¹' {a} ⊆ P.target)
    (hHeight : ∀ x ∈ P.source, F (P x) = f x)
    (p : M) (q : N) (p' q' : W) (hp : F p' < a) (hq : a < F q')
    (hBack : ∀ x : {x // f x = a},
      (Tendsto (fun t => H.flow (P x.val, t)) atBot (𝓝 p')) ↔
        Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p))
    (hForward : ∀ x : {x // f x = a},
      (Tendsto (fun t => H.flow (P x.val, t)) atTop (𝓝 q')) ↔
        Tendsto (fun t => B.flow (D x, t)) atTop (𝓝 q))
    (hMeet : ∃! x : {x // f x = a},
      Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p) ∧
        Tendsto (fun t => B.flow (D x, t)) atTop (𝓝 q)) :
    ∃ z : W, F z = a ∧
      Tendsto (fun t => H.flow (z, t)) atBot (𝓝 p') ∧
      Tendsto (fun t => H.flow (z, t)) atTop (𝓝 q') ∧
      ∀ y : W, Tendsto (fun t => H.flow (y, t)) atBot (𝓝 p') →
        Tendsto (fun t => H.flow (y, t)) atTop (𝓝 q') → ∃ s : ℝ, H.flow (y, s) = z := by
  obtain ⟨x₀, hx₀, hUnique⟩ := hMeet
  refine ⟨P x₀.val, (hHeight _ (hSource x₀)).trans x₀.property, (hBack x₀).mpr hx₀.1,
    (hForward x₀).mpr hx₀.2, ?_⟩
  intro y hBot hTop
  obtain ⟨s, hs, hBot', hTop'⟩ := exists_markedLevel_point_of_connecting_orbit hF H hp hq hBot hTop
  let z := H.flow (y, s)
  have hz : z ∈ P.target := hTarget (mem_singleton_iff.mpr hs)
  have hBackZ : P (P.symm z) = z := P.right_inv hz
  have hLevel : f (P.symm z) = a :=
    (hHeight _ (P.map_target hz)).symm.trans ((congrArg F hBackZ).trans hs)
  let x : {x // f x = a} := ⟨P.symm z, hLevel⟩
  have hX : x = x₀ := hUnique x ⟨(hBack x).mp (hBackZ.symm ▸ hBot'), (hForward x).mp (hBackZ.symm ▸ hTop')⟩
  exact ⟨s, hBackZ.symm.trans (congrArg (fun x : {x // f x = a} => P x.val) hX)⟩

end

end Uniruledness.AbelianCover
