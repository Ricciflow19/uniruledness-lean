import Uniruledness.AbelianCover.GeodesicSurgeryExteriorAssembly

/-! Geometric data for the two ends of a geodesic surgery profile. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ
private abbrev Indices (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m)
private abbrev Coords (m n : ℕ) := Indices m n → ℝ
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

/-- A common geodesic collar profile on a sphere-chart family. The
outer strip is a radial translation of the original metric and the
inner strip is the round product with normal scale `ρ ^ 2`. -/
structure FramedGeodesicProfile
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ)))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (R c₀ : ℝ) (Λ : Type*) where
  S : ℝ
  T : ℝ
  ρ : ℝ
  outerRadius : ℝ
  S_pos : 0 < S
  T_pos : 0 < T
  ρ_pos : 0 < ρ
  scale_lt : ρ ^ 2 < c₀
  outerRadius_pos : 0 < outerRadius
  outerRadius_add_half_lt : outerRadius + S / 2 < R
  basePole : Λ → Sphere E
  normalPole : Λ → Sphere V
  ambientCenter : Λ → M
  core : Λ → Set (Slice m n)
  phase : Λ → ℝ × Slice m n → (I → ℝ) × (I → ℝ)
  coefficients : Λ → Coords m n → Matrix (Indices m n) (Indices m n) ℝ
  cover : ∀ y : Sphere E × Sphere V, ∃ i,
    let C := surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)
    y ∈ C.source ∧ C y ∈ interior (core i)
  positive : ∀ i z, z ∈ core i → ∀ s < 2 * S,
    positiveSmoothCoordinateMetricAt (coefficients i) (collarCoordinatePoint s z)
  compatible : ∀ i j (y : Sphere E × Sphere V),
    let C := surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)
    let C' := surgerySphereSliceChart (m := m) (n := n) (basePole j) (normalPole j)
    let P := coordinateProductMap
      (surgeryCylinderSphereChart (k := n) (normalPole j) ∘ (surgeryCylinderSphereChart (k := n) (normalPole i)).symm)
      (surgeryCylinderSphereChart (k := m) (basePole j) ∘ (surgeryCylinderSphereChart (k := m) (basePole i)).symm)
    y ∈ C.source → y ∈ C'.source → C y ∈ core i → C' y ∈ core j → ∀ s < 2 * S,
      coefficients i (collarCoordinatePoint s (C y)) =
        coordinateMetricPullback (coefficients j) (coordinateCollarSliceMap P) (collarCoordinatePoint s (C y))
  outer : ∀ i z, z ∈ core i → ∀ s ∈ Ioo S (2 * S),
    let δ := outerRadius - S
    let C := surgerySphereSliceChart (m := m) (n := n) (basePole i) (normalPole i)
    DifferentiableAt ℝ (phase i) (s + δ, z) ∧
    tube ((C.symm z).1, (s + δ) • ((C.symm z).2 : V)) ∈ (chartAt (I → ℝ) (ambientCenter i)).source ∧
    (∀ᶠ w in 𝓝 (s + δ, z), chartAt (I → ℝ) (ambientCenter i)
      (tube ((C.symm w.2).1, w.1 • ((C.symm w.2).2 : V))) = (phase i w).1) ∧
    coefficients i =ᶠ[𝓝 (collarCoordinatePoint s z)] coordinateMetricPullback
      (coordinateGeodesicCollarPullbackMetric (riemannianPreferredChartMatrix G (ambientCenter i)) (phase i))
      (coordinateCollarRadialShift δ)
  inner : ∀ i z, z ∈ core i → ∀ s < -T, coefficients i (collarCoordinatePoint s z) =
    collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • Round n x) (Round m))
      (collarCoordinatePoint s z)

end

end Uniruledness.AbelianCover
