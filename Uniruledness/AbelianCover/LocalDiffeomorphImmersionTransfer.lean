import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-! Smooth immersions can be checked after precomposing by a
local diffeomorphism on the domain. -/

namespace Uniruledness.AbelianCover

open Filter Function Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E F X Y Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [IsManifold 𝓘(ℝ, D) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Y] [IsManifold 𝓘(ℝ, F) ∞ Z]

private abbrev J (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

/-- Smoothness passes from a composition with a domain local
diffeomorphism to the original map at the marked point. -/
theorem contMDiffAt_of_comp_localDiffeomorph {i : X → Y} {f : Y → Z} {x : X}
    (hi : IsLocalDiffeomorphAt (J D) (J E) ∞ i x)
    (h : ContMDiffAt (J D) (J F) ∞ (f ∘ i) x) :
    ContMDiffAt (J E) (J F) ∞ f (i x) := by
  obtain ⟨P, hp, hP⟩ := hi
  have hx : i x = P x := hP hp
  have ht : i x ∈ P.target := hx.symm ▸ P.map_source hp
  have hInv : P.symm (i x) = x := hx.symm ▸ P.left_inv hp
  have hNear : f =ᶠ[𝓝 (i x)] (f ∘ i) ∘ P.symm := by
    filter_upwards [P.open_target.eventually_mem ht] with z hz
    have hz' : i (P.symm z) = z := (hP (P.map_target hz)).trans (P.right_inv hz)
    exact (congrArg f hz').symm
  have hpInv : ContMDiffAt (J E) (J D) ∞ P.symm (i x) :=
    P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds ht)
  exact ((hInv.symm ▸ h).comp (i x) hpInv).congr_of_eventuallyEq hNear

/-- A map is a smooth immersion at a point if its composition
with a domain local diffeomorphism is a smooth immersion there. -/
theorem smooth_immersionAt_of_comp_localDiffeomorph {i : X → Y} {f : Y → Z} {x : X}
    (hi : IsLocalDiffeomorphAt (J D) (J E) ∞ i x)
    (h : ContMDiffAt (J D) (J F) ∞ (f ∘ i) x)
    (hImm : Injective (mfderiv (J D) (J F) (f ∘ i) x)) :
    ContMDiffAt (J E) (J F) ∞ f (i x) ∧
      Injective (mfderiv (J E) (J F) f (i x)) := by
  have hf := contMDiffAt_of_comp_localDiffeomorph hi h
  obtain ⟨L, hL⟩ := hi.isInvertible_mfderiv (by simp)
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (hi.contMDiffAt.mdifferentiableAt (by simp)), ← hL] at hImm
  refine ⟨hf, fun u v he => ?_⟩
  obtain ⟨u', rfl⟩ := L.surjective u
  obtain ⟨v', rfl⟩ := L.surjective v
  exact congrArg L (hImm he)

end

end Uniruledness.AbelianCover
