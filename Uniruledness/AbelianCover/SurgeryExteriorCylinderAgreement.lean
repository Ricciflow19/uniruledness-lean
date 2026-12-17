import Uniruledness.AbelianCover.SurgeryCylinderTangentMetric
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Comparing an exterior chart metric with the standard handle cylinder. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Cyl (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Coords (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m) → ℝ
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

variable {J : Type*} [Fintype J] [DecidableEq J] [TopologicalSpace M]
  [ChartedSpace (J → ℝ) M] [IsManifold 𝓘(ℝ, J → ℝ) ∞ M]

set_option maxHeartbeats 2600000 in
/-- A chart metric with the round cylinder coefficients yields the
correct native pairing on every cylinder tangent vector. The auxiliary
chart may use any fixed linear ordering of the coefficient coordinates. -/
theorem framedSurgeryExterior_cylinder_pairing_of_chart
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, J → ℝ) ∞ (J → ℝ) (TangentSpace (M := M) 𝓘(ℝ, J → ℝ)))
    (F : Cyl E V → M) (C : M → J → ℝ) (g : (J → ℝ) → Matrix J J ℝ)
    (p : Sphere E) (q : Sphere V) (d c : ℝ) (z : Coords m n)
    (hz : z ∈ (surgeryCylinderChartInverse p q d).source)
    (L : Coords m n ≃L[ℝ] (J → ℝ))
    (hF : MDifferentiableAt (CylModel m n) 𝓘(ℝ, J → ℝ) F (surgeryCylinderChartInverse p q d z))
    (hC : MDifferentiableAt 𝓘(ℝ, J → ℝ) 𝓘(ℝ, J → ℝ) C (F (surgeryCylinderChartInverse p q d z)))
    (hChart : C ∘ F ∘ surgeryCylinderChartInverse p q d =ᶠ[𝓝 z] L)
    (hG : ∀ u w : J → ℝ,
      let x := F (surgeryCylinderChartInverse p q d z)
      let D := mfderiv 𝓘(ℝ, J → ℝ) 𝓘(ℝ, J → ℝ) C x
      G.inner x u w = (D u) ⬝ᵥ (g (C x) *ᵥ D w))
    (hCoeff : coordinateMetricPullback g L z =
      collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => c • Round n x) (Round m)) z) :
    ∀ u w : (ℝ × Euc m) × Euc n,
      let y := surgeryCylinderChartInverse p q d z
      let D := mfderiv (CylModel m n) 𝓘(ℝ, J → ℝ) F y
      G.inner (F y) (D u) (D w) = framedSurgeryCylinderPairing c y u w := by
  let Q := surgeryCylinderChartInverse (m := m) (n := n) p q d
  let y := Q z
  let x := F y
  let A : Coords m n →L[ℝ] (ℝ × Euc m) × Euc n := mfderiv 𝓘(ℝ, Coords m n) (CylModel m n) Q z
  let D : (ℝ × Euc m) × Euc n →L[ℝ] (J → ℝ) := mfderiv (CylModel m n) 𝓘(ℝ, J → ℝ) F y
  let B : (J → ℝ) →L[ℝ] (J → ℝ) := mfderiv 𝓘(ℝ, J → ℝ) 𝓘(ℝ, J → ℝ) C x
  let Q' : PartialDiffeomorph 𝓘(ℝ, Coords m n) (CylModel m n) (Coords m n) (Cyl E V) ∞ :=
    { toPartialEquiv := Q.toPartialEquiv
      open_source := Q.open_source
      open_target := Q.open_target
      contMDiffOn_toFun := (surgeryCylinderChartInverse_smooth p q d).1
      contMDiffOn_invFun := (surgeryCylinderChartInverse_smooth p q d).2 }
  have hLoc : IsLocalDiffeomorphAt 𝓘(ℝ, Coords m n) (CylModel m n) ∞ Q z := Q'.isLocalDiffeomorphAt _ _ _ hz
  have hQ := hLoc.mdifferentiableAt (by simp)
  have hSurj : Function.Surjective A := (hLoc.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hEq : C x = L z := hChart.self_of_nhds
  have hL : (mfderiv 𝓘(ℝ, Coords m n) 𝓘(ℝ, J → ℝ) L z : Coords m n →L[ℝ] (J → ℝ)) =
      (L : Coords m n →L[ℝ] (J → ℝ)) :=
    (mfderiv_eq_fderiv (f := L) (x := z)).trans L.hasFDerivAt.fderiv
  have hD₁ : (mfderiv 𝓘(ℝ, Coords m n) 𝓘(ℝ, J → ℝ) (F ∘ Q) z : Coords m n →L[ℝ] (J → ℝ)) =
      D.comp A := mfderiv_comp z hF hQ
  have hD₂ : (mfderiv 𝓘(ℝ, Coords m n) 𝓘(ℝ, J → ℝ) (C ∘ F ∘ Q) z : Coords m n →L[ℝ] (J → ℝ)) =
      B.comp (D.comp A) := (mfderiv_comp z hC (hF.comp z hQ)).trans
        (congrArg (fun K : Coords m n →L[ℝ] (J → ℝ) => B.comp K) hD₁)
  have hChain : B.comp (D.comp A) = (L : Coords m n →L[ℝ] (J → ℝ)) :=
    hD₂.symm.trans (hChart.mfderiv_eq.trans hL)
  have hChainApply (v : Coords m n) : B (D (A v)) = L v :=
    congrArg (fun K : Coords m n →L[ℝ] (J → ℝ) => K v) hChain
  intro u w
  obtain ⟨u', rfl⟩ := hSurj u
  obtain ⟨w', rfl⟩ := hSurj w
  change G.inner x (D (A u')) (D (A w')) = framedSurgeryCylinderPairing c y (A u') (A w')
  have hPair : G.inner x (D (A u')) (D (A w')) =
      (L u') ⬝ᵥ (g (L z) *ᵥ L w') := by
    have h := hG (D (A u')) (D (A w'))
    change G.inner x (D (A u')) (D (A w')) = (B (D (A u'))) ⬝ᵥ (g (C x) *ᵥ B (D (A w'))) at h
    simpa only [hChainApply, hEq] using h
  calc
    _ = (L u') ⬝ᵥ (g (L z) *ᵥ L w') := hPair
    _ = u' ⬝ᵥ (coordinateMetricPullback g L z *ᵥ w') := by
      rw [coordinateMetricPullback_pair, L.hasFDerivAt.fderiv]
      rfl
    _ = _ := by
      rw [hCoeff]
      exact surgeryCylinderChartInverse_pair p q d c z u' w' hz

end

end Uniruledness.AbelianCover
