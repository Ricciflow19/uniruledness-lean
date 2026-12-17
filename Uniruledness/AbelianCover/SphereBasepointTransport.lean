import Uniruledness.AbelianCover.OnePointComplexProjectionObstruction
import Uniruledness.AbelianCover.SquareBasepointTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Free homotopies of two-spheres yield based comparisons by tracking
the basepoint. In a simply connected space the track may be replaced
by any path with the same endpoints. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped OnePoint Topology.Homotopy unitInterval

noncomputable section

variable {W : Type*} [TopologicalSpace W] {x y : W}
  {f g : C(OnePoint ℂ, W)} (hf : f ∞ = x) (hg : g ∞ = y)

/-- The track of infinity during a free homotopy of spheres. -/
def sphereBasepointTrack (H : f.Homotopy g) : Path x y :=
  (H.evalAt OnePoint.infty).cast hf.symm hg.symm

/-- The based squares of freely homotopic spheres agree after
rebasing along the track of infinity. -/
theorem onePointComplexGenLoop_homotopicRel_squareRebase
    (H : f.Homotopy g) :
    (onePointComplexGenLoop f hf).val.HomotopicRel
      (squareRebase (onePointComplexGenLoop g hg) (sphereBasepointTrack hf hg H)).val
      (Cube.boundary (Fin 2)) := by
  let C : C(Fin 2 → I, OnePoint ℂ) := unitSquareOnePointComplex.comp
    ⟨fun c => (c 0, c 1), (continuous_apply 0).prodMk (continuous_apply 1)⟩
  have hC (z : Fin 2 → I) (hz : z ∈ Cube.boundary (Fin 2)) : C z = ∞ := by
    rcases hz with ⟨i, hi⟩
    apply (unitSquareOnePointComplex_eq_infty_iff _).mpr
    fin_cases i
    · rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hi with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  let H' : (onePointComplexGenLoop f hf).val.Homotopy (onePointComplexGenLoop g hg).val :=
    H.comp (ContinuousMap.Homotopy.refl C)
  apply squareRebase_homotopicRel_of_boundary_sweep _ _ (sphereBasepointTrack hf hg H) H'
  intro t z hz
  change H (t, C z) = H (t, ∞)
  rw [hC z hz]

/-- In a simply connected ambient space, any connecting path may
replace the track of infinity in the based comparison. -/
theorem onePointComplexGenLoop_homotopicRel_squareRebase_of_simplyConnected
    [SimplyConnectedSpace W] (H : f.Homotopic g) (γ : Path x y) :
    (onePointComplexGenLoop f hf).val.HomotopicRel
      (squareRebase (onePointComplexGenLoop g hg) γ).val (Cube.boundary (Fin 2)) := by
  obtain ⟨H'⟩ := H
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (sphereBasepointTrack hf hg H') γ
  exact (onePointComplexGenLoop_homotopicRel_squareRebase hf hg H').trans
    (squareRebase_homotopicRel_of_path_homotopy (onePointComplexGenLoop g hg) K)

end

end Uniruledness.AbelianCover
