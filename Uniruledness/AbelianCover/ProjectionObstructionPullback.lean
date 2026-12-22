import Uniruledness.AbelianCover.ProjectionSecondHomotopyObstruction

/-! A based projection obstruction is pulled back along a continuous
map. In particular, a surjection on second homotopy retains an odd
class in the pulled-back projection family. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology
open scoped Topology.Homotopy

noncomputable section

variable {X V E J : Type*} [TopologicalSpace X] [TopologicalSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype J] [DecidableEq J]

private abbrev Coord := EuclideanSpace ℝ J
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))

local instance projectionPullbackNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance projectionPullbackNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

omit [FiniteDimensional ℝ E] [DecidableEq J] in
/-- Pull back all the projection ranges along a based map. -/
def BasedEuclideanProjectionFamily.pullback {v₀ : V} (f : C(V, X))
    (P : BasedEuclideanProjectionFamily X E (f v₀) J) :
    BasedEuclideanProjectionFamily V E v₀ J :=
  { projector := P.projector.comp f
    idempotent := fun v => P.idempotent (f v)
    rank := fun v => P.rank (f v)
    frame := P.frame
    orthonormal := P.orthonormal
    span_eq := P.span_eq }

set_option maxHeartbeats 4000000 in
/-- The vanishing of the obstruction on a based sphere agrees
with its vanishing after mapping the sphere to the target. -/
theorem BasedEuclideanProjectionFamily.pullback_spinSign_eq_one_iff
    {v₀ : V} (f : C(V, X)) (P : BasedEuclideanProjectionFamily X E (f v₀) J)
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J)
    (z : HomotopyGroup (Fin 2) V v₀) :
    (P.pullback f).secondHomotopySpinSign u hJ z = 1 ↔
      P.secondHomotopySpinSign u hJ (homotopyGroupInducedMap (N := Fin 2) f rfl z) = 1 := by
  induction z using Quotient.inductionOn with
  | _ p =>
    change (P.pullback f).secondHomotopySpinSign u hJ (Quotient.mk'' p) = 1 ↔
      P.secondHomotopySpinSign u hJ (Quotient.mk'' (postcomposeGenLoop f rfl p)) = 1
    rw [(P.pullback f).secondHomotopySpinSign_eq_one_iff_relative_frame u hJ p,
      P.secondHomotopySpinSign_eq_one_iff_relative_frame u hJ (postcomposeGenLoop f rfl p)]
    rfl

/-- Every odd class lifts across a surjective map on based second
homotopy, with odd obstruction for the pullback projection. -/
theorem BasedEuclideanProjectionFamily.exists_odd_pullback_class_of_surjective
    {v₀ : V} (f : C(V, X)) (P : BasedEuclideanProjectionFamily X E (f v₀) J)
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J)
    (hSurj : Surjective (homotopyGroupInducedMap (N := Fin 2) (x := v₀) f rfl))
    (hOdd : ∃ z, P.secondHomotopySpinSign u hJ z ≠ 1) :
    ∃ z, (P.pullback f).secondHomotopySpinSign u hJ z ≠ 1 := by
  obtain ⟨z, hz⟩ := hOdd
  obtain ⟨w, rfl⟩ := hSurj z
  exact ⟨w, fun h => hz ((P.pullback_spinSign_eq_one_iff f u hJ w).mp h)⟩

end

end Uniruledness.AbelianCover
