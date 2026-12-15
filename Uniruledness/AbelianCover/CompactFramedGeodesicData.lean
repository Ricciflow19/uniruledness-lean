import Uniruledness.AbelianCover.CompactSurgerySphereCharts
import Uniruledness.AbelianCover.CoordinateGeodesicStraightening
import Uniruledness.AbelianCover.CoordinateGeodesicCollarPositiveScalar
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility

/-! Local normal geodesics on compact cores of a single framed tube. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev NativeMetric :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

/-- The initial data of a framed normal tube on a finite compact cover.
Its local geodesic phases describe the same native endpoint map. The
limiting blocks are those of the normal round metric and induced base. -/
structure CompactFramedGeodesicData (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (R : ℝ) (Λ : Type*) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ R
  basePole : Λ → Sphere E
  normalPole : Λ → Sphere V
  ambientCenter : Λ → M
  core : Λ → Set (Slice m n)
  phase : Λ → ℝ × Slice m n → (I → ℝ) × (I → ℝ)
  baseMetric : Λ → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ
  compact : ∀ i, IsCompact (core i)
  cover : ∀ y : Sphere E × Sphere V, ∃ i,
    let C := surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)
    y ∈ C.source ∧ C y ∈ interior (core i)
  core_in_chart : ∀ i, core i ⊆ (surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)).target
  position : ∀ i z, z ∈ core i → ∀ t ∈ Ioo (-radius) radius,
    let C := surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)
    ContDiffAt ℝ ∞ (phase i) (t, z) ∧
    tube ((C.symm z).1, t • ((C.symm z).2 : V)) ∈ (chartAt (I → ℝ) (ambientCenter i)).source ∧
    ∀ᶠ w in 𝓝 (t, z), chartAt (I → ℝ) (ambientCenter i)
      (tube ((C.symm w.2).1, w.1 • ((C.symm w.2).2 : V))) = (phase i w).1
  smooth_germ : ∀ i z, z ∈ core i → ∀ᶠ w in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ (phase i) w
  gauss : ∀ i z, z ∈ core i → ∀ᶠ w in 𝓝 ((0 : ℝ), z),
    let g := riemannianPreferredChartMatrix G (ambientCenter i)
    coordinateGeodesicCollarPullbackMetric g (phase i) (collarCoordinatePoint w.1 w.2) =
      collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g (phase i)) (collarCoordinatePoint w.1 w.2)
  angular_zero : ∀ i z, z ∈ core i → ∀ᶠ w in 𝓝 z, ∀ a, coordinateGeodesicAngularDifferential (phase i) a (0, w) = 0
  mixed_zero : ∀ i z, z ∈ core i → ∀ᶠ w in 𝓝 z, ∀ a b,
    let g := riemannianPreferredChartMatrix G (ambientCenter i)
    fderiv ℝ (coordinateGeodesicAngularDifferential (phase i) a) (0, w) (1, 0) ⬝ᵥ
      (g (phase i (0, w)).1 *ᵥ coordinateGeodesicTangentDifferential (phase i) b (0, w)) = 0
  angular_round : ∀ i z, z ∈ core i → ∀ᶠ w in 𝓝 z, ∀ a b,
    let g := riemannianPreferredChartMatrix G (ambientCenter i)
    fderiv ℝ (coordinateGeodesicAngularDifferential (phase i) a) (0, w) (1, 0) ⬝ᵥ
      (g (phase i (0, w)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential (phase i) b) (0, w) (1, 0)) =
    conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection w) a b
  base_limit : ∀ i z, z ∈ core i → ∀ᶠ w in 𝓝 z, ∀ a b,
    let g := riemannianPreferredChartMatrix G (ambientCenter i)
    coordinateGeodesicTangentDifferential (phase i) a (0, w) ⬝ᵥ
      (g (phase i (0, w)).1 *ᵥ coordinateGeodesicTangentDifferential (phase i) b (0, w)) =
      baseMetric i (secondCoordinateProjection w) a b
  base_symm : ∀ i z a b, baseMetric i z a b = baseMetric i z b a
  base_pos : ∀ i z, z ∈ core i → (baseMetric i (secondCoordinateProjection z)).PosDef
  base_smooth : ∀ i z, z ∈ core i → ∀ a b,
    ContDiffAt ℝ ∞ (fun y => baseMetric i y a b) (secondCoordinateProjection z)
  base_change : ∀ i j (y : Sphere E × Sphere V),
    let C := surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)
    let C' := surgerySphereSliceChart (m := m) (n := n) (basePole j) (normalPole j)
    y ∈ C.source → y ∈ C'.source → C y ∈ core i → C' y ∈ core j →
    coordinateMetricPullback (baseMetric j)
      (surgeryCylinderSphereChart (k := m) (basePole j) ∘ (surgeryCylinderSphereChart (k := m) (basePole i)).symm)
      (secondCoordinateProjection (C y)) = baseMetric i (secondCoordinateProjection (C y))

end

end Uniruledness.AbelianCover
