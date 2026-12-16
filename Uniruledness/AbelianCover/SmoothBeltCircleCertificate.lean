import Uniruledness.AbelianCover.SmoothCircleRealParameter

/-! A smooth embedded circle, its unique belt crossing,
and the local real parametrization at that crossing. -/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance smoothBeltCircleCertificateDim : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

variable {F G X Y : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace G Y]

private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- A circle crossing a belt at one point, with a smooth
immersive parametrization and a nonzero axis speed there. -/
def HasSmoothCircleCrossingBelt (axis : ℝ → X) (belt : Set X) : Prop :=
  ∃ loop : C(Circle, X), IsClosedEmbedding loop ∧ ContMDiff (𝓡 1) (J F) ∞ loop ∧
    (∀ z : Circle, Injective (mfderiv (𝓡 1) (J F) loop z)) ∧
    (∃ z : Circle, ∀ a : Circle, loop a ∈ belt ↔ a = z) ∧
    ∃ (t₀ : ℝ) (θ : ℝ → ℝ), θ t₀ = 0 ∧ ContDiff ℝ ∞ θ ∧ 0 < deriv θ t₀ ∧
      (fun t => loop (Circle.exp (2 * Real.pi * t))) =ᶠ[𝓝 t₀] axis ∘ θ

/-- Transport the smooth circle and its belt and axis by
a diffeomorphism. -/
theorem HasSmoothCircleCrossingBelt.map_diffeomorph
    [IsManifold (J F) ∞ X] [IsManifold (J G) ∞ Y]
    {axis : ℝ → X} {belt : Set X} (h : HasSmoothCircleCrossingBelt (F := F) axis belt)
    (D : X ≃ₘ^∞⟮J F, J G⟯ Y) :
    HasSmoothCircleCrossingBelt (F := G) (D ∘ axis) (D '' belt) := by
  obtain ⟨loop, hEmb, hSm, hImm, ⟨z, hUnique⟩, t₀, θ, hθ₀, hθ, hDer, hLocal⟩ := h
  let g : C(Circle, Y) := (⟨D, D.contMDiff.continuous⟩ : C(X, Y)).comp loop
  refine ⟨g, D.toHomeomorph.isClosedEmbedding.comp hEmb, D.contMDiff.comp hSm, ?_, ⟨z, ?_⟩,
    t₀, θ, hθ₀, hθ, hDer, hLocal.fun_comp D⟩
  · intro q
    change Injective (mfderiv (𝓡 1) (J G) (D ∘ loop) q)
    rw [mfderiv_comp q ((D.contMDiff (loop q)).mdifferentiableAt (by simp))
      ((hSm q).mdifferentiableAt (by simp))]
    have hInv : Injective (mfderiv (J F) (J G) D (loop q)) := by
      have hComp := mfderiv_comp (loop q)
        ((D.symm.contMDiff (D (loop q))).mdifferentiableAt (by simp))
        ((D.contMDiff (loop q)).mdifferentiableAt (by simp))
      have he : D.symm ∘ D = (id : X → X) := funext D.symm_apply_apply
      rw [he, mfderiv_id] at hComp
      intro u v huv
      have hu := congrArg (mfderiv (J G) (J F) D.symm (D (loop q))) huv
      change ((mfderiv (J G) (J F) D.symm (D (loop q))).comp
        (mfderiv (J F) (J G) D (loop q))) u =
        ((mfderiv (J G) (J F) D.symm (D (loop q))).comp
          (mfderiv (J F) (J G) D (loop q))) v at hu
      rw [← hComp] at hu
      exact hu
    exact hInv.comp (hImm q)
  · intro a
    constructor
    · rintro ⟨x, hx, he⟩
      exact (hUnique a).mp ((D.injective he) ▸ hx)
    · intro he
      exact mem_image_of_mem D ((hUnique a).mpr he)

end

end Uniruledness.AbelianCover
