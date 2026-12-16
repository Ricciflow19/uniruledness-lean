import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility
import Uniruledness.AbelianCover.TransportedChartOrbitGerm

/-! Derivatives along the quadratic field in a chart
are positive multiples of the ambient flow derivatives. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

/-- A chart is aligned with the ambient gradient at a point
if its quadratic field maps to a positive rescaling of the
ambient field, as tested by smooth real functions. -/
def MorseDiskChartAlignedAt (T : E × V → M) (W : ∀ y : M, TangentSpace (Model D) y)
    (z : E × V) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ j : M → ℝ, ContMDiff (Model D) R ∞ j →
    let d : ℝ := mfderiv (Model D) R j (T z) (W (T z))
    fderiv ℝ (j ∘ T) z (quadraticMorseGradientField z) = s * d

theorem MorseDiskChartAlignedAt.congr {T S : E × V → M}
    {W : ∀ y : M, TangentSpace (Model D) y} {z : E × V}
    (h : MorseDiskChartAlignedAt T W z) (hEq : S =ᶠ[𝓝 z] T) :
    MorseDiskChartAlignedAt S W z := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun j hj => ?_⟩
  have hNear : j ∘ S =ᶠ[𝓝 z] j ∘ T := hEq.mono (fun _ ht => congrArg j ht)
  dsimp only
  rw [hNear.fderiv_eq, hEq.eq_of_nhds]
  exact h j hj

/-- A chart mapping the local quadratic trajectory to a
positive time change of an ambient trajectory is aligned
with the ambient field at its centre. -/
theorem morseDiskChartAlignedAt_of_orbit_germ
    (T : E × V → M) (z : E × V)
    (hT : ContMDiffAt (Model (E × V)) (Model D) ∞ T z)
    (W : ∀ y : M, TangentSpace (Model D) y) {γ : ℝ → M}
    (hγ : IsMIntegralCurve (I := Model D) γ W)
    {η : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hη : HasDerivAt η s 0)
    (h₀ : γ (η 0) = T z)
    (hOrb : (fun t => T (quadraticMorseGradientFlow t z)) =ᶠ[𝓝 0] (γ ∘ η)) :
    MorseDiskChartAlignedAt T W z := by
  refine ⟨s, hs, fun j hj => ?_⟩
  have hjT := ((hj.contMDiffAt (x := T z)).comp z hT).contDiffAt
  have hQ : HasDerivAt (fun t => quadraticMorseGradientFlow t z) (quadraticMorseGradientField z) 0 := by
    simpa only [quadraticMorseGradientFlow_zero] using hasDerivAt_quadraticMorseGradientFlow z 0
  have hL := (hjT.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hQ
    (quadraticMorseGradientFlow_zero z).symm
  let d : ℝ := mfderiv (Model D) R j (γ (η 0)) (W (γ (η 0)))
  have hJ : HasDerivAt (j ∘ γ) d (η 0) :=
    hasDerivAt_height_along_integralCurve j (hj.mdifferentiable (by simp)) W hγ (η 0)
  have hR : HasDerivAt ((j ∘ γ) ∘ η) (d * s) 0 := hJ.comp 0 hη
  have hEq : (j ∘ T) ∘ (fun t => quadraticMorseGradientFlow t z) =ᶠ[𝓝 0] (j ∘ γ) ∘ η :=
    hOrb.mono (fun _ ht => congrArg j ht)
  have hD := hL.deriv
  rw [hEq.deriv_eq, hR.deriv, mul_comm d s] at hD
  dsimp only [d] at hD
  rw [h₀] at hD
  exact hD.symm

end

end Uniruledness.AbelianCover
