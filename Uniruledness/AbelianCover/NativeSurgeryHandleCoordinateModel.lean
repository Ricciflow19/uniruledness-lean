import Uniruledness.AbelianCover.NativeSurgeryHandleMetric
import Uniruledness.AbelianCover.OpenSubsetRiemannianMetric
import Uniruledness.AbelianCover.LinearModelRiemannianMetric
import Uniruledness.AbelianCover.RiemannianProductSelfModel

/-! The PSC cap metric in the real coordinate model used for gluing. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

variable {I E V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (V : Type*) [NormedAddCommGroup V] := sphere (0 : V) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Coords (I : Type*) (n : ℕ) := I ⊕ Fin n → ℝ

/-- The open cap disk times the actual normal sphere. -/
abbrev nativeSurgeryHandleOpen (R : ℝ) : Opens (E × Sphere V) :=
  ⟨{x | ‖x.1‖ < R}, isOpen_lt continuous_fst.norm continuous_const⟩

/-- The product coordinate basis combines the disk basis and the
rescaled stereographic basis of the sphere. -/
def nativeSurgeryHandleBasis (e : (I → ℝ) ≃L[ℝ] E) (n : ℕ) :
    Coords I n ≃L[ℝ] (E × Euc n) :=
  realProductCoordinateBasis e (unitSphereRoundCoordinateBasis n)

/-- The bounded handle admits its PSC metric in the common real
coordinate model, with exactly the same tangent pairings as the native
torpedo times round construction. -/
theorem nativeSurgeryHandle_exists_coordinateModel_psc
    (a : ℝ) (ha : 0 < a) (e : (I → ℝ) ≃L[ℝ] E) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) {R : ℝ} (hR : 0 ≤ R) :
    let D := nativeSurgeryHandleOpen (E := E) (V := V) R
    letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
    letI : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
    let A := nativeSurgeryHandleBasis e n
    letI : ChartedSpace (Coords I n) D := realLinearChartedSpace (M := D) A.symm
    letI : IsManifold 𝓘(ℝ, Coords I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) A.symm
    ∃ c₀ > 0, ∀ (c : ℝ) (hc : 0 < c), c ≤ c₀ →
      ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, Coords I n) ∞ (Coords I n)
          (TangentSpace (M := D) 𝓘(ℝ, Coords I n)),
        (∀ q : D, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (Coords I n) q q)) ∧
        ∀ (q : D) (u w : Coords I n), G.inner q u w =
          (nativeSurgeryHandleRiemannianMetric a c ha hc).inner q.1 (A u) (A w) := by
  let D := nativeSurgeryHandleOpen (E := E) (V := V) R
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
  let A := nativeSurgeryHandleBasis e n
  let : ChartedSpace (Coords I n) D := realLinearChartedSpace (M := D) A.symm
  let : IsManifold 𝓘(ℝ, Coords I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) A.symm
  obtain ⟨c₀, hc₀, hPSC⟩ := nativeSurgeryHandle_exists_positiveScalarCurvature (V := V) (n := n) a ha e he hn hR
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc hcLe
  let G := productSelfRiemannianMetric (nativeTorpedoRiemannianMetric (E := E) a ha)
    (scaledNativeRoundSphereMetric (V := V) (n := n) c hc)
  let B := openSubsetRiemannianMetric D G
  have hG (p q : D) (hq : q ∈ (chartAt (E × Euc n) p).source) :
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix B p A)
        (A.symm (chartAt (E × Euc n) p q)) := by
    let x := A.symm (chartAt (E × Euc n) p q)
    have hx : A x ∈ (chartAt (E × Euc n) p).target := by
      change A (A.symm (chartAt (E × Euc n) p q)) ∈ _
      rw [A.apply_symm_apply]
      exact (chartAt (E × Euc n) p).map_source hq
    have hDisk : ‖e (firstCoordinateProjection x)‖ ≤ R := by
      have hX : (A x).1 = q.1.1 := by
        change (A (A.symm (chartAt (E × Euc n) p q))).1 = _
        rw [A.apply_symm_apply]
        change (chartAt E p.1.1 q.1.1) = _
        simp [chartAt_self_eq]
      change ‖(A x).1‖ ≤ R
      rw [hX]
      exact (show ‖q.1.1‖ < R from q.2).le
    apply openSubsetRiemannianMetric_positiveSmoothAt D G p A x hx
    have hM := funext (productSelfRiemannianMetric_coordinateMatrix (nativeTorpedoRiemannianMetric (E := E) a ha)
      (scaledNativeRoundSphereMetric (V := V) (n := n) c hc) p.1 e (unitSphereRoundCoordinateBasis n))
    change riemannianMetricCoordinateMatrix G p.1 A = _ at hM
    rw [hM]
    exact hPSC c hc hcLe p.1 x hDisk
  obtain ⟨G', hG', hEq⟩ := exists_linearModel_positiveRiemannianMetric B A hG
  refine ⟨G', hG', fun q u w => ?_⟩
  exact (hEq q u w).trans
    ((productSelfRiemannianMetric_inner_apply _ _ q.1 (A u) (A w)).trans
      (productRiemannianMetric_inner_apply _ _ q.1 (A u) (A w)).symm)

end

end Uniruledness.AbelianCover
