import Uniruledness.AbelianCover.HalfSpaceInteriorCoordinates
import Uniruledness.AbelianCover.OpenModelChange
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Regard a Euclidean smooth manifold as a half-space manifold all of
whose points are interior. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  {d : ℕ} [NeZero d]

private def linearToExpFirst (L : E ≃L[ℝ] Euc d) :
    PartialDiffeomorph 𝓘(ℝ, E) (𝓡∂ d) E (EuclideanHalfSpace d) ∞ :=
  let D : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, Euc d)⟯ Euc d :=
    { toEquiv := L.toEquiv
      contMDiff_toFun := L.contDiff.contMDiff
      contMDiff_invFun := L.symm.contDiff.contMDiff }
  D.toPartialDiffeomorph.trans (expFirstPartialDiffeomorph d)

private theorem linearToExpFirst_source (L : E ≃L[ℝ] Euc d) :
    (linearToExpFirst L).source = univ := by
  ext x
  exact ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, mem_univ _⟩⟩

/-- Apply a linear coordinate identification and exponentiate the
first coordinate of each chart. -/
@[instance_reducible]
def halfSpaceInteriorChartedSpace (L : E ≃L[ℝ] Euc d) : ChartedSpace (EuclideanHalfSpace d) M :=
  openModelChangeChartedSpace (linearToExpFirst L) (linearToExpFirst_source L)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The recharted space is a smooth half-space manifold. -/
theorem halfSpaceInteriorChartedSpace_isManifold (L : E ≃L[ℝ] Euc d) :
    letI := halfSpaceInteriorChartedSpace (M := M) L
    IsManifold (𝓡∂ d) ∞ M :=
  openModelChange_isManifold (linearToExpFirst L) (linearToExpFirst_source L)

/-- The identity between the original and recharted manifold is a
diffeomorphism. -/
def halfSpaceInteriorChartedSpace_diffeomorph (L : E ≃L[ℝ] Euc d) :
    letI := halfSpaceInteriorChartedSpace (M := M) L
    M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡∂ d⟯ M := by
  let := halfSpaceInteriorChartedSpace (M := M) L
  exact
    { toEquiv := Equiv.refl M
      contMDiff_toFun := contMDiff_id_to_openModelChange (linearToExpFirst L) (linearToExpFirst_source L)
      contMDiff_invFun := contMDiff_id_from_openModelChange (linearToExpFirst L) (linearToExpFirst_source L) }

/-- The new atlas introduces no boundary points. -/
theorem halfSpaceInteriorChartedSpace_isInteriorPoint (L : E ≃L[ℝ] Euc d) (x : M) :
    letI := halfSpaceInteriorChartedSpace (M := M) L
    (𝓡∂ d).IsInteriorPoint x := by
  let := halfSpaceInteriorChartedSpace (M := M) L
  let := halfSpaceInteriorChartedSpace_isManifold (M := M) L
  let D := halfSpaceInteriorChartedSpace_diffeomorph (M := M) L
  exact ((D.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).mp
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)))

end

end Uniruledness.AbelianCover
