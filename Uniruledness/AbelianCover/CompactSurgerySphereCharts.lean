import Uniruledness.AbelianCover.SurgeryCylinderCoordinates
import Uniruledness.AbelianCover.CompactChartCoordinateCover

/-! A finite compact stereographic cover of both surgery sphere factors. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped Topology

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ

/-- Slice coordinates use the normal sphere first and the base sphere
second, in agreement with the geodesic collar coefficient matrices. -/
def surgerySphereSliceChart (p : Sphere E) (q : Sphere V) :
    OpenPartialHomeomorph (Sphere E × Sphere V) (Slice m n) :=
  ((Homeomorph.prodComm (Sphere E) (Sphere V)).toOpenPartialHomeomorph.trans
    ((surgeryCylinderSphereChart (k := n) q).prod (surgeryCylinderSphereChart (k := m) p))).trans
    (realProductCoordinateBasis (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
      (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ))).symm.toHomeomorph.toOpenPartialHomeomorph

theorem surgerySphereSliceChart_symm_apply (p : Sphere E) (q : Sphere V) (z : Slice m n) :
    (surgerySphereSliceChart p q).symm z =
      ((surgeryCylinderSphereChart (k := m) p).symm (secondCoordinateProjection z),
       (surgeryCylinderSphereChart (k := n) q).symm (firstCoordinateProjection z)) := rfl

theorem surgerySphereSliceChart_mem_source (p : Sphere E) (q : Sphere V) :
    (p, q) ∈ (surgerySphereSliceChart (m := m) (n := n) p q).source := by
  have hp : p ∈ (surgeryCylinderSphereChart (k := m) p).source := by
    simpa only [surgeryCylinderSphereChart, realLinearModelChart_source] using
      mem_chart_source (EuclideanSpace ℝ (Fin m)) p
  have hq : q ∈ (surgeryCylinderSphereChart (k := n) q).source := by
    simpa only [surgeryCylinderSphereChart, realLinearModelChart_source] using
      mem_chart_source (EuclideanSpace ℝ (Fin n)) q
  change (True ∧ (q ∈ (surgeryCylinderSphereChart (k := n) q).source ∧
    p ∈ (surgeryCylinderSphereChart (k := m) p).source)) ∧ True
  exact ⟨⟨trivial, hq, hp⟩, trivial⟩

/-- Every family of angular and base coordinate germs at the points
of the sphere product has finite compact cores with open inner balls
covering that product. -/
theorem exists_finite_compact_surgery_sphere_charts
    (U : Sphere E × Sphere V → Set (Slice m n))
    (hU : ∀ y : Sphere E × Sphere V, U y ∈ 𝓝 (surgerySphereSliceChart y.1 y.2 y)) :
    let C (y : Sphere E × Sphere V) := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    ∃ (Y : Finset (Sphere E × Sphere V)) (r : Sphere E × Sphere V → ℝ),
      (∀ y, 0 < r y) ∧
      (∀ y ∈ Y, closedBall (C y y) (r y) ⊆ (C y).target ∩ U y) ∧
      (∀ y ∈ Y, IsCompact (closedBall (C y y) (r y))) ∧
      ∀ x : Sphere E × Sphere V, ∃ y ∈ Y, x ∈ (C y).source ∧ C y x ∈ ball (C y y) (r y) := by
  intro C
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (Sphere V) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact exists_finite_compact_chart_cores C (fun y => surgerySphereSliceChart_mem_source y.1 y.2) U hU

end

end Uniruledness.AbelianCover
