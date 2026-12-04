import Uniruledness.AppendixA.ToricDescendedLineBundles
import Uniruledness.AppendixA.ToricCocycleCones
import Uniruledness.AppendixA.ToricSectionGluing

/-!
# The effective cone of geometric line bundles

The cone is taken in real Cartier coordinates, using actual line bundles
with nonzero global sections on the toric scheme.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry

universe u
variable (K : Type u) [Field K]

noncomputable def realEffectiveLineBundleCone : PointedCone ℝ RealCartierCoordinates :=
  PointedCone.hull ℝ {p | ∃ (M : (toricScheme K).Modules) (hq : M.IsQuasicoherent) (hf : HasLocalFrames M),
    (∃ x : Γ(M, ⊤), x ≠ 0) ∧ p = (@lineBundleCoordinates K _ M hq hf).toRealCoordinates}

theorem realEffectiveLineBundleCone_eq_cocycleCone :
    realEffectiveLineBundleCone K = realEffectiveCocycleCone K := by
  unfold realEffectiveLineBundleCone realEffectiveCocycleCone
  congr 1
  ext p
  constructor
  · rintro ⟨M, hq, hf, hnz, rfl⟩
    letI := hq
    let c := maximalChartFramesCocycle K (maximalChartFramesOfLocalFrames K M hf)
    refine ⟨c, c.hasNonzeroSection_iff_effectiveCoordinates.mpr ?_, rfl⟩
    exact (lineBundleCoordinates_nonzero_section_iff_effective K M hf).mp hnz
  · rintro ⟨c, hc, rfl⟩
    let M := cocycleGluedModule K c
    let hf := cocycleGluedModule_hasLocalFrames K c
    have hcoord : lineBundleCoordinates K M hf = c.coordinates :=
      cocycleGluedModule_lineBundleCoordinates K c
    refine ⟨M, inferInstance, hf, (lineBundleCoordinates_nonzero_section_iff_effective K M hf).mpr ?_, ?_⟩
    · rw [hcoord]
      exact c.hasNonzeroSection_iff_effectiveCoordinates.mp hc
    · rw [hcoord]

theorem realEffectiveLineBundleCone_eq :
    realEffectiveLineBundleCone K = boundaryEffectivePointedCone := by
  rw [realEffectiveLineBundleCone_eq_cocycleCone, realEffectiveCocycleCone_eq]

theorem realEffectiveLineBundleCone_isClosed :
    IsClosed (realEffectiveLineBundleCone K : Set RealCartierCoordinates) := by
  rw [realEffectiveLineBundleCone_eq_cocycleCone]
  exact realEffectiveCocycleCone_isClosed K

/-- The class `3L` lies outside the closure of the effective cone in real Cartier coordinates. -/
theorem threeL_notMem_closure_realEffectiveLineBundleCone :
    threeL.toRealCoordinates ∉ closure (realEffectiveLineBundleCone K : Set RealCartierCoordinates) := by
  rw [(realEffectiveLineBundleCone_isClosed K).closure_eq, realEffectiveLineBundleCone_eq]
  change threeL.toRealCoordinates ∉ realEffectiveBoundaryCone
  rw [show threeL = ⟨-3, 0, 2⟩ by decide]
  change ((-3, 0, 2) : RealCartierCoordinates) ∉ realEffectiveBoundaryCone
  rw [mem_realEffectiveBoundaryCone_iff]
  norm_num

end Uniruledness.AppendixA
