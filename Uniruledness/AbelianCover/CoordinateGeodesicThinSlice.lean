import Uniruledness.AbelianCover.CoordinateGeodesicCollarMetric
import Uniruledness.AbelianCover.LocalSmoothRadialDivision
import Uniruledness.AbelianCover.ThinTubeSliceCoordinates

/-! Smooth thin-tube blocks for slices of a coordinate geodesic variation. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J

/-- The angular differential of the position map, before dividing by radius. -/
def coordinateGeodesicAngularDifferential (Ψ : Param I J → V M × V M) (i : I) (p : Param I J) : V M :=
  fderiv ℝ (fun q => (Ψ q).1) p (0, Pi.single (.inl i) 1)

/-- The differential of the position map in a base-coordinate direction. -/
def coordinateGeodesicTangentDifferential (Ψ : Param I J → V M × V M) (i : J) (p : Param I J) : V M :=
  fderiv ℝ (fun q => (Ψ q).1) p (0, Pi.single (.inr i) 1)

private def metricPairAlong (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M)
    (u v : Param I J → V M) (p : Param I J) : ℝ :=
  u p ⬝ᵥ (g (Ψ p).1 *ᵥ v p)

private theorem metricPairAlong_eventually_contDiffAt (g : V M → Matrix M M ℝ)
    (Ψ : Param I J → V M × V M) (u v : Param I J → V M) (z₀ : Slice I J)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ a b, ContDiffAt ℝ ∞ (fun x => g x a b) (Ψ p).1)
    (hu : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ u p)
    (hv : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ v p) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (metricPairAlong g Ψ u v) p := by
  filter_upwards [hΨ, hg, hu, hv] with p hFp hGp hUp hVp
  have hU (i : M) := (contDiff_apply ℝ (fun _ : M => ℝ) i).contDiffAt.comp p hUp
  have hV (i : M) := (contDiff_apply ℝ (fun _ : M => ℝ) i).contDiffAt.comp p hVp
  have hG (i j : M) := (hGp i j).comp p hFp.fst
  unfold metricPairAlong
  simp only [dotProduct, Matrix.mulVec]
  exact ContDiffAt.sum fun i _ => (hU i).mul (ContDiffAt.sum fun j _ => (hG i j).mul (hV j))

set_option maxHeartbeats 2000000 in
/-- A geodesic slice has smooth angular and mixed blocks after removing their
quadratic radial factors. The limiting angular block is the Gram matrix of
the radial derivatives of the unscaled angular differentials. -/
theorem coordinateGeodesicSlicePullbackMetric_exists_thinTubeBlocks
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ a b, ContDiffAt ℝ ∞ (fun x => g x a b) (Ψ p).1)
    (hSymm : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ a b, g (Ψ p).1 a b = g (Ψ p).1 b a)
    (hAngular₀ : ∀ᶠ z in 𝓝 z₀, ∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0)
    (hMixed₀ : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0) :
    ∃ (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
      (B : ℝ → Slice I J → Matrix J J ℝ),
      (∀ i j, ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (fun q => A q.1 q.2 i j) p) ∧
      (∀ i j, ContDiff ℝ ∞ (fun q : Param I J => C q.1 q.2 i j)) ∧
      (∀ i j, ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (fun q => B q.1 q.2 i j) p) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), z₀), coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2 =
        thinTubeSliceMetric A C B p.1 p.2) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), z₀), (∀ i j, A p.1 p.2 i j = A p.1 p.2 j i) ∧
        ∀ i j, B p.1 p.2 i j = B p.1 p.2 j i) ∧
      (∀ r z i j, B r z i j = coordinateGeodesicTangentDifferential Ψ i (r, z) ⬝ᵥ
        (g (Ψ (r, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (r, z))) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ i j, A 0 z i j =
        fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
          (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) := by
  classical
  let U := coordinateGeodesicAngularDifferential Ψ
  let T := coordinateGeodesicTangentDifferential Ψ
  let H (p : Param I J) := g (Ψ p).1
  have hAngular (i : I) : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (U i) p :=
    hΨ.mono fun p hp => (hp.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hTangent (j : J) : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (T j) p :=
    hΨ.mono fun p hp => (hp.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  choose D hD hDFactor hDValue using fun i : I => exists_local_smooth_radial_factor_pi (U i) z₀
    (hAngular i) (hAngular₀.mono fun z hz => hz i)
  let rawC (i : I) (j : J) := metricPairAlong g Ψ (D i) (T j)
  have hRawC (i j) : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (rawC i j) p :=
    metricPairAlong_eventually_contDiffAt g Ψ (D i) (T j) z₀ hΨ hg
      (.of_forall fun _ => (hD i).contDiffAt) (hTangent j)
  have hRaw₀ (i j) : ∀ᶠ z in 𝓝 z₀, rawC i j (0, z) = 0 := by
    filter_upwards [hDValue i, hMixed₀] with z hz h
    change D i (0, z) ⬝ᵥ (H (0, z) *ᵥ T j (0, z)) = 0
    rw [hz]
    exact h i j
  choose Q hQ hQFactor _ using fun (i : I) (j : J) =>
    exists_local_smooth_radial_factor (rawC i j) z₀ (hRawC i j) (hRaw₀ i j)
  let A (r : ℝ) (z : Slice I J) := Matrix.of fun i j => metricPairAlong g Ψ (D i) (D j) (r, z)
  let C (r : ℝ) (z : Slice I J) := Matrix.of fun i j => Q i j (r, z)
  let B (r : ℝ) (z : Slice I J) := Matrix.of fun i j => metricPairAlong g Ψ (T i) (T j) (r, z)
  refine ⟨A, C, B, ?_, fun i j => hQ i j, ?_, ?_, ?_, fun _ _ _ _ => rfl, ?_⟩
  · intro i j
    exact metricPairAlong_eventually_contDiffAt g Ψ (D i) (D j) z₀ hΨ hg
      (.of_forall fun _ => (hD i).contDiffAt) (.of_forall fun _ => (hD j).contDiffAt)
  · intro i j
    exact metricPairAlong_eventually_contDiffAt g Ψ (T i) (T j) z₀ hΨ hg (hTangent i) (hTangent j)
  · filter_upwards [Filter.eventually_all.mpr hDFactor, Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr (hQFactor i), hSymm] with p hAng hMix hG
    ext (i | i) (j | j)
    · change U i p ⬝ᵥ (H p *ᵥ U j p) = p.1 ^ 2 * A p.1 p.2 i j
      rw [hAng i, hAng j, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
      change p.1 * (p.1 * (D i p ⬝ᵥ (H p *ᵥ D j p))) = p.1 ^ 2 * (D i p ⬝ᵥ (H p *ᵥ D j p))
      ring
    · change U i p ⬝ᵥ (H p *ᵥ T j p) = p.1 ^ 2 * Q i j p
      rw [hAng i, smul_dotProduct]
      change p.1 * rawC i j p = p.1 ^ 2 * Q i j p
      rw [hMix i j]
      ring
    · change T i p ⬝ᵥ (H p *ᵥ U j p) = p.1 ^ 2 * Q j i p
      rw [coordinateMetricPair_symm (H p) hG, hAng j, smul_dotProduct]
      change p.1 * rawC j i p = p.1 ^ 2 * Q j i p
      rw [hMix j i]
      ring
    · rfl
  · exact hSymm.mono fun p hp => ⟨fun i j => coordinateMetricPair_symm (H p) hp (D i p) (D j p),
      fun i j => coordinateMetricPair_symm (H p) hp (T i p) (T j p)⟩
  · filter_upwards [Filter.eventually_all.mpr hDValue] with z hz
    intro i j
    change D i (0, z) ⬝ᵥ (H (0, z) *ᵥ D j (0, z)) = _
    rw [hz i, hz j]

end

end Uniruledness.AbelianCover
