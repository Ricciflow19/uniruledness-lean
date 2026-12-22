import Uniruledness.AbelianCover.CollaredFramedSphereTubeApprox
import Uniruledness.AbelianCover.HalfSpaceInteriorSurgery
import Uniruledness.AbelianCover.CompactCollaredSecondHomotopyFinite
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! The compact manifold, its incoming normalization collar, and a
full boundary collar are the data carried through the two-sphere
surgery iteration. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology.Homotopy

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev BordismModel := 𝓡∂ 7
private abbrev CollarTime := Set.Ico (0 : ℝ) 1

local instance : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance : IsManifold 𝓘(ℝ, Zmodel) ω Z := normalizationComplexPoints_isRealManifold

/-- A compact smooth seven-manifold with an incoming
normalization collar and a full compact boundary collar. -/
structure CollaredNormalizationManifold (B : Type) [TopologicalSpace B] where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace (EuclideanHalfSpace 7) carrier]
  [smooth : IsManifold BordismModel ∞ carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  incomingRegion : Opens carrier
  incomingInterval : Opens (EuclideanHalfSpace 1)
  incomingZero : (0 : EuclideanHalfSpace 1) ∈ incomingInterval
  incomingCollar : (Z × incomingInterval) ≃ₘ^∞⟮𝓘(ℝ, Zmodel).prod (𝓡∂ 1), BordismModel⟯ incomingRegion
  boundaryRegion : Opens carrier
  boundaryCollar : (B × CollarTime) ≃ₜ boundaryRegion
  boundary_subset : BordismModel.boundary carrier ⊆ boundaryRegion
  boundary_zero_mem_boundary : ∀ b, (boundaryCollar (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∈ BordismModel.boundary carrier
  positive_interior : ∀ b t, 0 < t.val → (boundaryCollar (b, t)).val ∈ BordismModel.interior carrier

attribute [instance] CollaredNormalizationManifold.topology
  CollaredNormalizationManifold.charted CollaredNormalizationManifold.smooth
  CollaredNormalizationManifold.compact CollaredNormalizationManifold.hausdorff

namespace CollaredNormalizationManifold

variable {B : Type} [TopologicalSpace B]

/-- The incoming normalization is the zero slice of its collar. -/
def incoming (C : CollaredNormalizationManifold B) : C(Z, C.carrier) :=
  (OpenProductLineSlice.ofBoundaryCollar C.incomingRegion C.incomingInterval C.incomingZero C.incomingCollar).inclusion

private theorem halfSpaceZero_boundary : (𝓡∂ 1).IsBoundaryPoint (0 : EuclideanHalfSpace 1) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The incoming normalization lies in the ambient boundary. -/
theorem incoming_mem_boundary (C : CollaredNormalizationManifold B) (z : Z) :
    C.incoming z ∈ BordismModel.boundary C.carrier := by
  let t : C.incomingInterval := ⟨0, C.incomingZero⟩
  let d : Z × C.incomingInterval → C.carrier := Subtype.val ∘ C.incomingCollar
  have hLoc := isLocalDiffeomorph_inclusion_comp_diffeomorph C.incomingRegion C.incomingCollar
  change BordismModel.IsBoundaryPoint (d (z, t))
  apply ((hLoc (z, t)).isBoundaryPoint_iff (by simp)).mp
  change (z, t) ∈ (𝓘(ℝ, Zmodel).prod (𝓡∂ 1)).boundary (Z × C.incomingInterval)
  rw [ModelWithCorners.boundary_prod]
  exact Or.inl ⟨mem_univ _, ((isLocalDiffeomorph_opensInclusion (I := 𝓡∂ 1) C.incomingInterval
    t).isBoundaryPoint_iff (by simp)).mpr halfSpaceZero_boundary⟩

/-- The boundary atlas in the standard six-dimensional linear
coordinates of the half-space boundary. -/
@[instance_reducible]
def boundaryCharts (C : CollaredNormalizationManifold B) :
    ChartedSpace (Fin 6 → ℝ) (BordismModel.boundary C.carrier) :=
  linearBoundaryChartedSpace BordismModel (halfSpaceLinearBoundaryCoordinates 6) (M := C.carrier)

/-- The marked incoming component, with values in the boundary. -/
def incomingBoundary (C : CollaredNormalizationManifold B) (z : Z) :
    BordismModel.boundary C.carrier :=
  ⟨C.incoming z, C.incoming_mem_boundary z⟩

end CollaredNormalizationManifold

/-- A compact collared normalization manifold at the stage of
surgery on its second homotopy group. -/
structure CollaredNormalizationSurgeryState (B : Type) [TopologicalSpace B]
    extends CollaredNormalizationManifold B where
  [simplyConnected : SimplyConnectedSpace toCollaredNormalizationManifold.carrier]

attribute [instance] CollaredNormalizationSurgeryState.simplyConnected

namespace CollaredNormalizationSurgeryState

variable {B : Type} [TopologicalSpace B]

/-- The incoming normalization is the zero slice of its collar. -/
def incoming (C : CollaredNormalizationSurgeryState B) : C(Z, C.carrier) :=
  C.toCollaredNormalizationManifold.incoming

/-- The basepoint used for the relative second homotopy group. -/
def basepoint (C : CollaredNormalizationSurgeryState B) : C.carrier :=
  C.incoming (normalizationExceptionalWallSphere OnePoint.infty)

/-- The homomorphism whose surjectivity is obtained by surgery. -/
def incomingSecondHomotopy (C : CollaredNormalizationSurgeryState B) :
    HomotopyGroup (Fin 2) Z (normalizationExceptionalWallSphere OnePoint.infty) →*
      HomotopyGroup (Fin 2) C.carrier C.basepoint :=
  homotopyGroupInducedMap C.incoming rfl

/-- The incoming normalization lies in the ambient boundary. -/
theorem incoming_mem_boundary (C : CollaredNormalizationSurgeryState B) (z : Z) :
    C.incoming z ∈ BordismModel.boundary C.carrier :=
  C.toCollaredNormalizationManifold.incoming_mem_boundary z

/-- The inherited boundary coordinates. -/
@[instance_reducible]
def boundaryCharts (C : CollaredNormalizationSurgeryState B) :=
  C.toCollaredNormalizationManifold.boundaryCharts

/-- The marked incoming component with values in the boundary. -/
def incomingBoundary (C : CollaredNormalizationSurgeryState B) (z : Z) :
    BordismModel.boundary C.carrier :=
  C.toCollaredNormalizationManifold.incomingBoundary z

/-- Both collar hypotheses are enough to frame a representative in
every relative class, and the ambient second homotopy is finitely
generated. -/
theorem compact_relative_tube_representatives [CompactSpace B] (C : CollaredNormalizationSurgeryState B) :
    NormalizationRelativeTubeRepresentatives BordismModel C.incoming :=
  normalizationBoundaryCollar_exists_interior_tube_representatives_of_compact BordismModel
    C.incomingRegion C.incomingInterval C.incomingZero C.incomingCollar
    C.boundaryRegion C.boundaryCollar C.boundary_subset C.positive_interior

theorem secondHomotopy_fg [CompactSpace B] (C : CollaredNormalizationSurgeryState B) :
    Group.FG (HomotopyGroup (Fin 2) C.carrier C.basepoint) :=
  secondHomotopy_fg_of_compact_full_boundary_collar BordismModel
    C.boundaryRegion C.boundaryCollar C.boundary_subset C.positive_interior C.basepoint

end CollaredNormalizationSurgeryState

end

end Uniruledness.AbelianCover
