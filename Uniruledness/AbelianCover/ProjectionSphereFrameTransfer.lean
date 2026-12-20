import Uniruledness.AbelianCover.OnePointComplexProjectionObstruction
import Uniruledness.AbelianCover.ContinuousOrthonormalProjectionFrames
import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates

/-! The second-homotopy projection obstruction only depends on
whether the pulled-back range bundle has a continuous frame.
Continuous fiberwise injective maps of equal-rank ranges transfer
such frames, without requiring agreement of the original bases. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology
open scoped OnePoint

noncomputable section

variable {X Y E F J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype J] [DecidableEq J]

private abbrev Coord := EuclideanSpace ℝ J
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))

local instance projectionSphereTransferNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance projectionSphereTransferNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

/-- A continuous orthonormal frame on a pulled-back sphere
projection can be adjusted by one constant orthogonal coordinate
change to match any prescribed base frame. -/
theorem BasedEuclideanProjectionFamily.sphereSpinSign_eq_one_iff_unbased_frame
    {x₀ : X} (P : BasedEuclideanProjectionFamily X E x₀ J)
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J)
    (g : C(OnePoint ℂ, X)) (hg : g ∞ = x₀) :
    P.secondHomotopySpinSign u hJ (Quotient.mk'' (onePointComplexGenLoop g hg)) = 1 ↔
      ∃ v : C(OnePoint ℂ, J → E), (∀ z, Orthonormal ℝ (v z)) ∧
        ∀ z, Submodule.span ℝ (range (v z)) = (P.projector (g z)).toLinearMap.range := by
  rw [P.sphereSpinSign_eq_one_iff_frame u hJ g hg]
  constructor
  · rintro ⟨v, _, hV, hSpan⟩
    exact ⟨v, hV, hSpan⟩
  · rintro ⟨v, hV, hSpan⟩
    have hSame : Submodule.span ℝ (range (v ∞)) = Submodule.span ℝ (range P.frame) := by
      rw [hSpan, hg, P.span_eq]
    let T := orthonormalFrameCoordinateMap (v ∞) P.frame
    have hT : Isometry T := orthonormalFrameCoordinateMap_isometry (hV ∞) P.orthonormal hSame
    let w : C(OnePoint ℂ, J → E) :=
      ⟨fun z => transformOrthonormalFrame (v z) T,
        continuous_transformOrthonormalFrame v.continuous continuous_const⟩
    exact ⟨w, transformOrthonormalFrame_coordinateMap (hV ∞) P.orthonormal hSame,
      fun z => transformOrthonormalFrame_orthonormal (hV z) hT,
      fun z => (transformOrthonormalFrame_span (hV z) hT).trans (hSpan z)⟩

set_option maxHeartbeats 7500000 in
/-- Transfer triviality of the sphere projection obstruction through
a continuous family of linear maps that are injective on the input
projection ranges and take them into the output ranges of equal
rank. -/
theorem sphereSpinSign_eq_one_of_projection_range_injection
    {x₀ : X} {y₀ : Y}
    (P : BasedEuclideanProjectionFamily X E x₀ J)
    (Q : BasedEuclideanProjectionFamily Y F y₀ J)
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J)
    (g : C(OnePoint ℂ, X)) (hg : g ∞ = x₀)
    (f : C(OnePoint ℂ, Y)) (hf : f ∞ = y₀)
    (L : OnePoint ℂ → F →L[ℝ] E) (hL : Continuous L)
    (hMap : ∀ z, MapsTo (L z) (Q.projector (f z)).toLinearMap.range
      (P.projector (g z)).toLinearMap.range)
    (hInj : ∀ z, InjOn (L z) (Q.projector (f z)).toLinearMap.range)
    (hQ : Q.secondHomotopySpinSign u hJ (Quotient.mk'' (onePointComplexGenLoop f hf)) = 1) :
    P.secondHomotopySpinSign u hJ (Quotient.mk'' (onePointComplexGenLoop g hg)) = 1 := by
  obtain ⟨v, hV, hSpan⟩ := (Q.sphereSpinSign_eq_one_iff_unbased_frame u hJ f hf).mp hQ
  let raw (z : OnePoint ℂ) (j : J) := L z (v z j)
  have hRaw : Continuous raw := continuous_pi fun j => hL.clm_apply ((continuous_apply j).comp v.continuous)
  have hMem (z : OnePoint ℂ) (j : J) : v z j ∈ (Q.projector (f z)).toLinearMap.range :=
    hSpan z ▸ Submodule.subset_span (mem_range_self j)
  have hLI (z : OnePoint ℂ) : LinearIndependent ℝ (raw z) := by
    apply (hV z).linearIndependent.map (f := (L z).toLinearMap)
    rw [hSpan z]
    apply Submodule.disjoint_def.mpr
    intro x hx he
    exact hInj z hx (Submodule.zero_mem _) ((LinearMap.mem_ker.mp he).trans (map_zero (L z)).symm)
  let w : C(OnePoint ℂ, J → E) :=
    ⟨fun z => gramNormalizeFrame (raw z), continuous_gramNormalizeFrame hRaw hLI⟩
  apply (P.sphereSpinSign_eq_one_iff_unbased_frame u hJ g hg).mpr
  refine ⟨w, fun z => gramNormalizeFrame_orthonormal (hLI z), fun z => ?_⟩
  rw [show w z = gramNormalizeFrame (raw z) from rfl, gramNormalizeFrame_span (hLI z)]
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hMap z (hMem z j)
  · rw [P.rank, finrank_span_eq_card (hLI z)]

end

end Uniruledness.AbelianCover
