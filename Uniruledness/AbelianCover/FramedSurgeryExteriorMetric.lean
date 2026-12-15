import Uniruledness.AbelianCover.FramedSurgeryExteriorCharts
import Uniruledness.AbelianCover.PositiveMetricSmoothAtlas
import Uniruledness.AbelianCover.SurgeryExteriorCylinderAgreement

/-! Turn compatible PSC collar coefficients into a native exterior metric. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Cyl (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Coords (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m) → ℝ
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

set_option maxHeartbeats 2500000 in
/-- Compatible PSC collar coefficients can be inserted into the exterior
while retaining the old native metric on the specified outer open set.
Where the inner coefficients are the standard product, the resulting
tangent pairing matches the handle in the common logarithmic cylinder. -/
theorem exists_framedSurgeryExterior_metric_from_charts {Λ : Type*}
    (G : NativeMetric (I := I) (M := M)) (W : Set M) (hW : IsOpen W)
    (hG : ∀ x ∈ W, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (I → ℝ) x x))
    (F : OpenPartialHomeomorph (Cyl E V) M)
    (hF : ContMDiffOn (CylModel m n) (Model I) ∞ F F.source)
    (hFi : ContMDiffOn (Model I) (CylModel m n) ∞ F.symm F.target)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Λ → Sphere E) (q : Λ → Sphere V) (d c t₀ : ℝ)
    (U : Λ → Set M) (hU : ∀ i, IsOpen (U i))
    (hCover : ∀ x : M, x ∈ W ∨ ∃ i, x ∈ U i)
    (hInnerCover : ∀ y ∈ F.source, y.1.1 < t₀ → ∃ i, F y ∈ U i)
    (g : Λ → (I → ℝ) → Matrix I I ℝ) :
    let C (i : Λ) := framedSurgeryExteriorChart F L (p i) (q i) d
    (∀ i, U i ⊆ (C i).source) →
    (∀ i x, x ∈ U i → positiveSmoothCoordinateMetricAt (g i) (C i x)) →
    (∀ i j x, x ∈ U i → x ∈ U j →
      g i (C i x) = coordinateMetricPullback (g j) (C j ∘ (C i).symm) (C i x)) →
    (∀ i a x, x ∈ U i → x ∈ W → x ∈ (chartAt (I → ℝ) a).source →
      g i (C i x) = coordinateMetricPullback (riemannianPreferredChartMatrix G a)
        (chartAt (I → ℝ) a ∘ (C i).symm) (C i x)) →
    (∀ i y, y ∈ F.source → y.1.1 < t₀ → F y ∈ U i →
      let z := (surgeryCylinderChartInverse (p i) (q i) d).symm y
      coordinateMetricPullback (g i) L z =
        collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => c • Round n x) (Round m)) z) →
    ∃ G' : NativeMetric (I := I) (M := M),
      (∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G' x) (chartAt (I → ℝ) x x)) ∧
      (∀ x ∈ W, ∀ u w : I → ℝ, G'.inner x u w = G.inner x u w) ∧
      ∀ y ∈ F.source, y.1.1 < t₀ → ∀ u w : (ℝ × Euc m) × Euc n,
        let D := mfderiv (CylModel m n) (Model I) F y
        G'.inner (F y) (D u) (D w) = framedSurgeryCylinderPairing c y u w := by
  intro C hSub hPSC hJoin hOld hRound
  have hSm (i : Λ) : ContMDiffOn (Model I) (Model I) ∞ (C i) (C i).source :=
    (framedSurgeryExteriorChart_smooth F hF hFi L (p i) (q i) d).1
  have hInv (i : Λ) : ContMDiffOn (Model I) (Model I) ∞ (C i).symm (C i).target :=
    (framedSurgeryExteriorChart_smooth F hF hFi L (p i) (q i) d).2
  obtain ⟨G', hG', hFix, hPair⟩ := exists_riemannianMetric_replacement G W hW hG C U hU hSub hCover
    hSm hInv g hPSC hJoin hOld
  refine ⟨G', hG', hFix, ?_⟩
  intro y hy ht u w
  obtain ⟨i, hi⟩ := hInnerCover y hy ht
  let Q := surgeryCylinderChartInverse (m := m) (n := n) (p i) (q i) d
  have hC : F y ∈ (C i).source := hSub i hi
  have hyQ : y ∈ Q.target := by
    have h := hC
    change F y ∈ (framedSurgeryExteriorChart F L (p i) (q i) d).source at h
    rw [framedSurgeryExteriorChart_source] at h
    have h' : F.symm (F y) ∈ Q.target := h.2
    rwa [F.left_inv hy] at h'
  let z := Q.symm y
  have hz : z ∈ Q.source := Q.map_target hyQ
  have hQ : Q z = y := Q.right_inv hyQ
  have hFy : MDifferentiableAt (CylModel m n) (Model I) F y :=
    (hF.contMDiffAt (F.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hCy : MDifferentiableAt (Model I) (Model I) (C i) (F y) :=
    ((hSm i).contMDiffAt ((C i).open_source.mem_nhds hC)).mdifferentiableAt (by simp)
  have hChart := framedSurgeryExteriorChart_comp_cylinder_germ F L (p i) (q i) d z hz (hQ.symm ▸ hy)
  have h := framedSurgeryExterior_cylinder_pairing_of_chart G' F (C i) (g i) (p i) (q i) d c z hz L
    (hQ.symm ▸ hFy) (hQ.symm ▸ hCy) hChart
    (fun u' w' => hQ.symm ▸ hPair i (F y) hi u' w') (hRound i y hy ht hi) u w
  change G'.inner (F (Q z)) (mfderiv (CylModel m n) (Model I) F (Q z) u)
    (mfderiv (CylModel m n) (Model I) F (Q z) w) = _ at h
  rw [hQ] at h
  exact h

end

end Uniruledness.AbelianCover
