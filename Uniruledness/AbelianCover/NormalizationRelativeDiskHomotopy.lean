import Uniruledness.AbelianCover.NormalizationComplexSimplyConnectedConclusion
import Uniruledness.AbelianCover.CollaredNormalizationSurgeryState
import Uniruledness.AbelianCover.RelativeCubeFixedBoundary
import Uniruledness.AbelianCover.SquareBoundaryContractibility

/-! Concrete relative path and disk consequences of the
two-connectivity obtained by interior surgery. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev z₀ := normalizationExceptionalWallSphere OnePoint.infty

variable {B : Type} [TopologicalSpace B]

/-- A path whose endpoints belong to the incoming normalization
can be deformed with endpoints fixed into the normalization. -/
theorem normalization_incoming_path_homotopic_into_boundary
    (C : CollaredNormalizationSurgeryState B) {a b : Z} (p : Path (C.incoming a) (C.incoming b)) :
    ∃ q : Path a b, p.Homotopic (q.map C.incoming.continuous) := by
  letI := normalizationComplexPoints_simplyConnected
  let q := PathConnectedSpace.somePath a b
  exact ⟨q, SimplyConnectedSpace.paths_homotopic _ _⟩

/-- A disk whose boundary is parametrized in the incoming
normalization can be homotoped into it through maps of pairs,
after the relative two-sphere surgeries make the incoming
second-homotopy map surjective. -/
theorem normalization_incoming_disk_homotopic_into_boundary_as_pair
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (f : C(I^(Fin 2), C.carrier)) (b : C(Cube.boundary (Fin 2), Z))
    (hBoundary : ∀ z : Cube.boundary (Fin 2), f z.val = C.incoming (b z)) :
    ∃ (g : C(I^(Fin 2), Z)) (K : f.Homotopy (C.incoming.comp g)),
      ∀ t (z : Cube.boundary (Fin 2)), K (t, z.val) ∈ range C.incoming := by
  letI := normalizationComplexPoints_simplyConnected
  obtain ⟨H⟩ := squareBoundary_homotopic_const_of_simplyConnected b z₀
  exact exists_cube_pair_homotopy_into_image_of_homotopyGroup_surjective
    C.incoming z₀ h₂ f b hBoundary H

/-- After the relative surgery, a disk whose boundary factors
through the normalization can be moved into that boundary while
fixing its boundary pointwise. -/
theorem normalization_incoming_disk_homotopic_rel_boundary
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (f : C(I^(Fin 2), C.carrier)) (b : C(Cube.boundary (Fin 2), Z))
    (hBoundary : ∀ z : Cube.boundary (Fin 2), f z.val = C.incoming (b z)) :
    ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = b z) ∧
      f.HomotopicRel (C.incoming.comp g) (Cube.boundary (Fin 2)) := by
  letI := normalizationComplexPoints_simplyConnected
  obtain ⟨H⟩ := squareBoundary_homotopic_const_of_simplyConnected b z₀
  exact exists_cube_homotopicRel_into_image_of_homotopyGroup_surjective C.incoming z₀ h₂ f b hBoundary H

end

end Uniruledness.AbelianCover
