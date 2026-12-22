import Uniruledness.AbelianCover.SurgeryCylinderCoordinates
import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric

/-! Identify the reparametrized exterior chart with geodesic flow on its outer strip. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Cyl (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ
private abbrev Coords (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m) → ℝ

variable {I : Type*} [Fintype I] [TopologicalSpace M] [ChartedSpace (I → ℝ) M]

set_option maxHeartbeats 1900000 in
/-- On the outer strip the extended cylinder uses the radial shift of
the original geodesic flow. The neighborhood equality identifies the
transition, including its derivatives, in the ambient preferred chart. -/
theorem geodesicExterior_chart_eventuallyEq_position
    (U : Opens M) (F : OpenPartialHomeomorph (Cyl E V) U)
    (tube tube' : OpenPartialHomeomorph (Sphere E × V) M)
    (p₀ : Sphere E) (q₀ : Sphere V) (p : M) (s d d' a b : ℝ) (q : Slice m n)
    (Ψ : ℝ × Slice m n → (I → ℝ) × (I → ℝ))
    (hz : collarCoordinatePoint s q ∈ (surgeryCylinderChartInverse p₀ q₀ d).source)
    (hy : surgeryCylinderChartInverse p₀ q₀ d (collarCoordinatePoint s q) ∈ F.source)
    (ht : s + d ∈ Ioo a b)
    (hF : ∀ y ∈ F.source, (F y).1 = tube' (y.1.2, Real.exp y.1.1 • (y.2 : V)))
    (hOuter : ∀ t ∈ Ioo a b, ∀ x v, ‖v‖ = 1 → tube' (x, Real.exp t • v) = tube (x, (t + d' - d) • v))
    (hΨ : ∀ᶠ w in 𝓝 (s + d', q),
      chartAt (I → ℝ) p (tube ((surgeryCylinderSphereChart (k := m) p₀).symm (secondCoordinateProjection w.2),
        w.1 • ((surgeryCylinderSphereChart (k := n) q₀).symm (firstCoordinateProjection w.2) : V))) = (Ψ w).1) :
    chartAt (I → ℝ) p ∘ Subtype.val ∘ F ∘ surgeryCylinderChartInverse p₀ q₀ d =ᶠ[𝓝 (collarCoordinatePoint s q)]
      fun w => (Ψ (collarCoordinateComponents (coordinateCollarRadialShift d' w))).1 := by
  let z := collarCoordinatePoint s q
  let Q := surgeryCylinderChartInverse (m := m) (n := n) p₀ q₀ d
  let A (w : Coords m n) := collarCoordinateComponents (coordinateCollarRadialShift d' w)
  have hN : ∀ᶠ w in 𝓝 z, Q w ∈ F.source := (Q.continuousAt hz).eventually (F.open_source.eventually_mem hy)
  have hT : ∀ᶠ w in 𝓝 z, (Q w).1.1 ∈ Ioo a b :=
    (Q.continuousAt hz).fst.fst.eventually (isOpen_Ioo.eventually_mem ht)
  have hA : Continuous A := (collarCoordinateComponents (I := Fin n ⊕ Fin m)).continuous.comp
    ((continuous_id.add continuous_const).congr (fun w => (coordinateCollarRadialShift_eq_add d' w).symm))
  have hZ : A z = (s + d', q) := rfl
  have hΨ' : ∀ᶠ w in 𝓝 z,
      chartAt (I → ℝ) p (tube ((surgeryCylinderSphereChart (k := m) p₀).symm (secondCoordinateProjection (A w).2),
        (A w).1 • ((surgeryCylinderSphereChart (k := n) q₀).symm (firstCoordinateProjection (A w).2) : V))) =
        (Ψ (A w)).1 := (hZ ▸ hA.continuousAt.tendsto).eventually hΨ
  filter_upwards [hN, hT, hΨ'] with w hwF hwT hwΨ
  change chartAt (I → ℝ) p (F (Q w)).1 = (Ψ (A w)).1
  rw [hF _ hwF, hOuter _ hwT _ _ (norm_eq_of_mem_sphere (Q w).2)]
  have hRad : (Q w).1.1 + d' - d = (A w).1 := by
    change (collarCoordinateComponents w).1 + d + d' - d = (collarCoordinateComponents w).1 + d'
    ring
  rw [hRad]
  exact hwΨ

end

end Uniruledness.AbelianCover
