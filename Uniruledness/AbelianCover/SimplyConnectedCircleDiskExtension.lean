import Uniruledness.AbelianCover.FundamentalGroupCircleRepresentative
import Uniruledness.AbelianCover.DiskCylinderBoundaryRetraction

/-! In a simply connected space, every continuous map of the
geometric unit circle extends over the closed complex unit disc. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Extend a geometric circle map continuously across its disk. -/
theorem exists_circle_disk_extension (f : C(Circle, X)) :
    ∃ F : C(closedBall (0 : ℂ) 1, X), ∀ z : Circle, F (sphereToClosedUnitDisk ℂ z) = f z := by
  let g : C(Circle, X) := ContinuousMap.const _ (f 1)
  have hLoop : (fundamentalCircleLoop.map f.continuous).Homotopic (Path.refl (f 1)) :=
    (simply_connected_iff_loops_nullhomotopic.mp inferInstance).2 _ _
  have hBase : f 1 = g 1 := rfl
  have hEq : (fundamentalCircleLoop.map g.continuous).cast hBase hBase = Path.refl (f 1) := by
    ext t
    rfl
  obtain ⟨H⟩ := circle_homotopic_of_based_loop_homotopic (f := f) (g := g) hBase (by rw [hEq]; exact hLoop)
  obtain ⟨K, _, hK⟩ := exists_disk_homotopy_extension ℂ
    (ContinuousMap.const (closedBall (0 : ℂ) 1) (f 1)) H.symm.toContinuousMap (fun z => H.symm.apply_zero z)
  let F : C(closedBall (0 : ℂ) 1, X) :=
    ⟨fun x => K (1, x), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨F, fun z => (hK 1 z).trans (H.symm.apply_one z)⟩

end

end Uniruledness.AbelianCover
