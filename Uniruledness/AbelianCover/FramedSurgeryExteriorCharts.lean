import Uniruledness.AbelianCover.SurgeryCylinderCoordinates

/-! The charts induced on the exterior by its logarithmic cylinder. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Cyl (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Coords (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m) → ℝ

variable {I : Type*} [Fintype I] [TopologicalSpace M] [ChartedSpace (I → ℝ) M]

/-- On the annular exterior, use time and the two sphere coordinates
from the common cylinder. A linear equivalence fixes the coefficient order. -/
def framedSurgeryExteriorChart (F : OpenPartialHomeomorph (Cyl E V) M)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Sphere E) (q : Sphere V) (d : ℝ) :
    OpenPartialHomeomorph M (I → ℝ) :=
  realLinearModelChart L (F.symm.trans (surgeryCylinderChartInverse p q d).symm)

omit [ChartedSpace (I → ℝ) M] in
theorem framedSurgeryExteriorChart_source (F : OpenPartialHomeomorph (Cyl E V) M)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Sphere E) (q : Sphere V) (d : ℝ) :
    (framedSurgeryExteriorChart F L p q d).source =
      F.target ∩ F.symm ⁻¹' (surgeryCylinderChartInverse (m := m) (n := n) p q d).target := by
  simp [framedSurgeryExteriorChart, realLinearModelChart]

omit [ChartedSpace (I → ℝ) M] in
/-- The exterior chart inverts its cylinder parametrization throughout
the common open domain. This equality determines its tangent map. -/
theorem framedSurgeryExteriorChart_comp_cylinder_germ (F : OpenPartialHomeomorph (Cyl E V) M)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Sphere E) (q : Sphere V) (d : ℝ)
    (z : Coords m n) (hz : z ∈ (surgeryCylinderChartInverse p q d).source)
    (hy : surgeryCylinderChartInverse p q d z ∈ F.source) :
    framedSurgeryExteriorChart F L p q d ∘ F ∘ surgeryCylinderChartInverse p q d =ᶠ[𝓝 z] L := by
  let Q := surgeryCylinderChartInverse (m := m) (n := n) p q d
  have hNear : ∀ᶠ x in 𝓝 z, Q x ∈ F.source := (Q.continuousAt hz).eventually (F.open_source.eventually_mem hy)
  filter_upwards [Q.open_source.eventually_mem hz, hNear] with x hx hy'
  change L (Q.symm (F.symm (F (Q x)))) = L x
  rw [F.left_inv hy', Q.left_inv hx]

omit [ChartedSpace (I → ℝ) M] in
/-- On overlaps the exterior chart change is a slice chart change,
conjugated by the fixed linear coefficient order. -/
theorem framedSurgeryExteriorChart_transition_germ (F : OpenPartialHomeomorph (Cyl E V) M)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p p' : Sphere E) (q q' : Sphere V) (d : ℝ)
    (z : Coords m n) (hz : z ∈ (surgeryCylinderChartInverse p q d).source)
    (hy : surgeryCylinderChartInverse p q d z ∈ F.source) :
    framedSurgeryExteriorChart F L p' q' d ∘ (framedSurgeryExteriorChart F L p q d).symm =ᶠ[𝓝 (L z)]
      L ∘ coordinateCollarSliceMap (coordinateProductMap
        (surgeryCylinderSphereChart (k := n) q' ∘ (surgeryCylinderSphereChart (k := n) q).symm)
        (surgeryCylinderSphereChart (k := m) p' ∘ (surgeryCylinderSphereChart (k := m) p).symm)) ∘ L.symm := by
  let Q := surgeryCylinderChartInverse (m := m) (n := n) p q d
  let Q' := surgeryCylinderChartInverse (m := m) (n := n) p' q' d
  let u := coordinateProductMap
    (surgeryCylinderSphereChart (k := n) q' ∘ (surgeryCylinderSphereChart (k := n) q).symm)
    (surgeryCylinderSphereChart (k := m) p' ∘ (surgeryCylinderSphereChart (k := m) p).symm)
  have h : Q'.symm ∘ Q = coordinateCollarSliceMap u := surgeryCylinderChart_transition p p' q q' d
  have hQ₀ : ContinuousAt Q (L.symm (L z)) := by
    rw [L.symm_apply_apply]
    exact Q.continuousAt hz
  have hQ : ContinuousAt (Q ∘ L.symm) (L z) := hQ₀.comp L.symm.continuous.continuousAt
  have hNear : ∀ᶠ x in 𝓝 (L z), Q (L.symm x) ∈ F.source := hQ.eventually (by
    change ∀ᶠ y in 𝓝 (Q (L.symm (L z))), y ∈ F.source
    rw [L.symm_apply_apply]
    exact F.open_source.eventually_mem hy)
  filter_upwards [hNear] with x hx
  change L (Q'.symm (F.symm (F (Q (L.symm x))))) = L (coordinateCollarSliceMap u (L.symm x))
  rw [F.left_inv hx]
  exact congrArg L (congrFun h (L.symm x))

set_option maxHeartbeats 1000000 in
/-- The induced exterior charts are smooth with smooth inverse. -/
theorem framedSurgeryExteriorChart_smooth (F : OpenPartialHomeomorph (Cyl E V) M)
    (hF : ContMDiffOn (CylModel m n) 𝓘(ℝ, I → ℝ) ∞ F F.source)
    (hFi : ContMDiffOn 𝓘(ℝ, I → ℝ) (CylModel m n) ∞ F.symm F.target)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Sphere E) (q : Sphere V) (d : ℝ) :
    let C := framedSurgeryExteriorChart F L p q d
    ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ C C.source ∧
      ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ C.symm C.target := by
  let Q := surgeryCylinderChartInverse (m := m) (n := n) p q d
  let C := framedSurgeryExteriorChart F L p q d
  have hL : ContMDiff 𝓘(ℝ, Coords m n) 𝓘(ℝ, I → ℝ) ∞ L := L.contDiff.contMDiff
  have hLi : ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, Coords m n) ∞ L.symm := L.symm.contDiff.contMDiff
  have hQ : ContMDiffOn 𝓘(ℝ, Coords m n) (CylModel m n) ∞ Q Q.source :=
    (surgeryCylinderChartInverse_smooth p q d).1
  have hQi : ContMDiffOn (CylModel m n) 𝓘(ℝ, Coords m n) ∞ Q.symm Q.target :=
    (surgeryCylinderChartInverse_smooth p q d).2
  constructor
  · change ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ (L ∘ Q.symm ∘ F.symm) C.source
    rw [framedSurgeryExteriorChart_source]
    exact hL.comp_contMDiffOn (hQi.comp (hFi.mono inter_subset_left) (fun _ hx => hx.2))
  · change ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ (F ∘ Q ∘ L.symm) C.target
    have hSrc : C.target = L.symm ⁻¹' (Q.source ∩ Q ⁻¹' F.source) := by
      simp [C, Q, framedSurgeryExteriorChart, realLinearModelChart]
    rw [hSrc]
    exact (hF.comp (hQ.mono inter_subset_left) (fun _ hx => hx.2)).comp hLi.contMDiffOn (mapsTo_preimage _ _)

end

end Uniruledness.AbelianCover
