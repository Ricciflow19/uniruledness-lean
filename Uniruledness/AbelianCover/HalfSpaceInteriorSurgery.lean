import Uniruledness.AbelianCover.HalfSpaceAtlasChange
import Uniruledness.AbelianCover.HalfSpaceBoundaryAtlas
import Uniruledness.AbelianCover.InteriorFramedSurgeryBoundary

/-! Interior framed surgery for manifolds with the standard half-space
model. The cap atlas is supplied by the smooth open half-space
coordinates. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {W E V : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev surgeryHalfSpace (m n : ℕ) := 𝓡∂ (m + n + 1)

variable [ChartedSpace (EuclideanHalfSpace (m + n + 1)) W]
  [IsManifold (surgeryHalfSpace m n) ∞ W]

private abbrev halfSpaceCapOpen (b : ℝ) : Opens (E × Sphere V) :=
  ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩

private def halfSpaceCapCoordinates (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (m n : ℕ)
    [Fact (Module.finrank ℝ E = m + 1)] : (E × Euc n) ≃L[ℝ] Euc (m + n + 1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Fact.out (p := Module.finrank ℝ E = m + 1)]
    omega)

@[instance_reducible]
private def halfSpaceCapChart (b : ℝ) : ChartedSpace (EuclideanHalfSpace (m + n + 1))
    (halfSpaceCapOpen (E := E) (V := V) b) :=
  let K := halfSpaceCapOpen (E := E) (V := V) b
  let : ChartedSpace (E × Euc n) K :=
    inferInstanceAs (ChartedSpace (ModelProd E (Euc n)) K)
  halfSpaceInteriorChartedSpace (halfSpaceCapCoordinates E m n)

set_option maxHeartbeats 6300000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- Interior framed surgery on a compact smooth manifold with boundary
produces a compact smooth manifold with diffeomorphic boundary, with
the diffeomorphism induced by the part retained from the original
manifold. -/
theorem exists_halfSpaceInteriorFramedSurgery_with_radial_data
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) (surgeryHalfSpace m n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (surgeryHalfSpace m n) ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hSource : tube.source = univ ×ˢ ball (0 : V) r) :
    let I := surgeryHalfSpace m n
    let B := halfSpaceLinearBoundaryCoordinates (m + n)
    ∃ (ρ : W → ℝ) (hρ : Continuous ρ),
      let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let K := halfSpaceCapOpen (E := E) (V := V) b
      ∃ e : OpenPartialHomeomorph U K,
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        (∀ (p : Sphere E) (v : V), ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) ∧
        (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
        letI := halfSpaceCapChart (E := E) (V := V) (m := m) (n := n) b
        letI := openOverlapChartedSpace (E := EuclideanHalfSpace (m + n + 1)) e
        IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) ∧
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
        ∃ hMan : IsManifold I ∞ (OpenOverlapGlue e),
          letI := hMan
          letI := linearBoundaryChartedSpace I B (M := W)
          letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
          ∃ D : I.boundary W ≃ₘ^∞⟮𝓘(ℝ, Fin (m + n) → ℝ), 𝓘(ℝ, Fin (m + n) → ℝ)⟯
              I.boundary (OpenOverlapGlue e),
            ∀ x : I.boundary W, ∃ y : U, y.1 = x.1 ∧ (D x).1 = openOverlapGlueInl e y := by
  let I := surgeryHalfSpace m n
  let K := halfSpaceCapOpen (E := E) (V := V) b
  let : IsManifold ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ (E × Sphere V) := IsManifold.prod E (Sphere V)
  have hNative : IsManifold ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ K := inferInstance
  let : ChartedSpace (E × Euc n) K :=
    inferInstanceAs (ChartedSpace (ModelProd E (Euc n)) K)
  have hMan : IsManifold 𝓘(ℝ, E × Euc n) ∞ K := by
    rw [show 𝓘(ℝ, E × Euc n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hNative
  let := hMan
  let L := halfSpaceCapCoordinates E m n
  let chart := halfSpaceCapChart (E := E) (V := V) (m := m) (n := n) b
  let := chart
  have hCap : IsManifold I ∞ K := halfSpaceInteriorChartedSpace_isManifold (M := K) L
  let D := halfSpaceInteriorChartedSpace_diffeomorph (M := K) L
  have hFrom : ContMDiff ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ (id : K → K) := by
    rw [← show 𝓘(ℝ, E × Euc n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact D.contMDiff
  have hTo : ContMDiff I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ (id : K → K) := by
    rw [← show 𝓘(ℝ, E × Euc n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact D.symm.contMDiff
  exact exists_interiorFramedSurgery_preserves_boundary_with_radial_data I (halfSpaceLinearBoundaryCoordinates (m + n))
    p₀ q₀ tube hTube hTubeInv ha hac hcb hbr hSource chart hCap hFrom hTo
    (halfSpaceInteriorChartedSpace_isInteriorPoint L)

set_option maxHeartbeats 6300000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- Interior framed surgery on a compact smooth manifold with boundary
produces a compact smooth manifold with diffeomorphic boundary, with
the diffeomorphism induced by the part retained from the original
manifold. -/
theorem exists_halfSpaceInteriorFramedSurgery
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) (surgeryHalfSpace m n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (surgeryHalfSpace m n) ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hSource : tube.source = univ ×ˢ ball (0 : V) r) :
    let I := surgeryHalfSpace m n
    let B := halfSpaceLinearBoundaryCoordinates (m + n)
    ∃ (ρ : W → ℝ) (hρ : Continuous ρ),
      let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let K := halfSpaceCapOpen (E := E) (V := V) b
      ∃ e : OpenPartialHomeomorph U K,
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        letI := halfSpaceCapChart (E := E) (V := V) (m := m) (n := n) b
        letI := openOverlapChartedSpace (E := EuclideanHalfSpace (m + n + 1)) e
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
        ∃ hMan : IsManifold I ∞ (OpenOverlapGlue e),
          letI := hMan
          letI := linearBoundaryChartedSpace I B (M := W)
          letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
          ∃ D : I.boundary W ≃ₘ^∞⟮𝓘(ℝ, Fin (m + n) → ℝ), 𝓘(ℝ, Fin (m + n) → ℝ)⟯
              I.boundary (OpenOverlapGlue e),
            ∀ x : I.boundary W, ∃ y : U, y.1 = x.1 ∧ (D x).1 = openOverlapGlueInl e y := by
  obtain ⟨ρ, hρ, e, hES, hET, hSwap, _, _, _, _, hCompact, hT2, hMan, D, hD⟩ :=
    exists_halfSpaceInteriorFramedSurgery_with_radial_data p₀ q₀ tube hTube hTubeInv ha hac hcb hbr hSource
  exact ⟨ρ, hρ, e, hES, hET, hSwap, hCompact, hT2, hMan, D, hD⟩

end

end Uniruledness.AbelianCover
