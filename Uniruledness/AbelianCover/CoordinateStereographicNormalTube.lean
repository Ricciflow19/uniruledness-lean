import Uniruledness.AbelianCover.CoordinateGeodesicThinSliceInitialData
import Uniruledness.AbelianCover.ScaledStereographicEmbedding

/-! Stereographic normal directions for coordinate geodesic tubes. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

/-- Initial velocities given by a stereographic chart on the unit normal sphere. -/
def coordinateStereographicNormalVelocity (v : E) (e : V I →L[ℝ] PoleOrthogonal v)
    (ν : V J → E →L[ℝ] V M) (z : Slice I J) : V M :=
  ν (secondCoordinateProjection z) (scaledStereographicEmbedding v (e (firstCoordinateProjection z)))

omit [DecidableEq M] [DecidableEq I] [DecidableEq J] in
theorem coordinateStereographicNormalVelocity_contDiffAt {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ν : V J → E →L[ℝ] V M) (z : Slice I J)
    (hν : ContDiffAt ℝ ∞ ν (secondCoordinateProjection z)) :
    ContDiffAt ℝ ∞ (coordinateStereographicNormalVelocity v e ν) z :=
  (hν.comp z (secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt).clm_apply
    (((scaledStereographicEmbedding_contDiff hv).comp
      (e.contDiff.comp (firstCoordinateProjection (I := I) (J := J)).contDiff)).contDiffAt)

omit [DecidableEq M] in
/-- The angular derivative of the initial velocity lies in the normal frame
and is the stereographic derivative in that frame. -/
theorem coordinateStereographicNormalVelocity_fderiv_angular {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ν : V J → E →L[ℝ] V M) (z : Slice I J) (i : I)
    (hν : DifferentiableAt ℝ ν (secondCoordinateProjection z)) :
    fderiv ℝ (coordinateStereographicNormalVelocity v e ν) z (Pi.single (.inl i) 1) =
      ν (secondCoordinateProjection z)
        (fderiv ℝ (scaledStereographicEmbedding v) (e (firstCoordinateProjection z)) (e (Pi.single i 1))) := by
  let P := firstCoordinateProjection (I := I) (J := J)
  let Q := secondCoordinateProjection (I := I) (J := J)
  let d : Slice I J := Pi.single (.inl i) 1
  have hP : P d = Pi.single i 1 := by
    funext k
    simp [P, d, firstCoordinateProjection, Pi.single_apply]
  have hQ : Q d = 0 := by
    funext k
    simp [Q, d, secondCoordinateProjection]
  have hξ := ((scaledStereographicEmbedding_contDiff hv).differentiable (by simp) (e (P z))).hasFDerivAt.comp z
    (e.comp P).hasFDerivAt
  have hV := (hν.hasFDerivAt.comp z Q.hasFDerivAt).clm_apply hξ
  change fderiv ℝ (coordinateStereographicNormalVelocity v e ν) z d = _
  rw [show fderiv ℝ (coordinateStereographicNormalVelocity v e ν) z = _ from hV.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    hP, hQ, map_zero, zero_apply, add_zero, Function.comp_apply]
  rfl

omit [DecidableEq M] in
/-- In an orthonormal normal frame, the angular Gram matrix of the initial
velocity is the round stereographic metric. -/
theorem coordinateStereographicNormalVelocity_angularGram_round
    (g : V M → Matrix M M ℝ) (s : V J → V M) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ν : V J → E →L[ℝ] V M) (z : Slice I J)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (hν : DifferentiableAt ℝ ν (secondCoordinateProjection z))
    (hIsom : ∀ u w : E,
      ν (secondCoordinateProjection z) u ⬝ᵥ (g (s (secondCoordinateProjection z)) *ᵥ ν (secondCoordinateProjection z) w) = ⟪u, w⟫_ℝ)
    (i j : I) :
    fderiv ℝ (coordinateStereographicNormalVelocity v e ν) z (Pi.single (.inl i) 1) ⬝ᵥ
      (g (s (secondCoordinateProjection z)) *ᵥ
        fderiv ℝ (coordinateStereographicNormalVelocity v e ν) z (Pi.single (.inl j) 1)) =
        conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j := by
  let x := firstCoordinateProjection z
  have hNorm : ‖e x‖ ^ 2 = ∑ k, (x k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp only [dotProduct, pow_two]
  rw [coordinateStereographicNormalVelocity_fderiv_angular hv e ν z i hν,
    coordinateStereographicNormalVelocity_fderiv_angular hv e ν z j hν, hIsom,
    scaledStereographicEmbedding_fderiv_inner hv, he]
  change (4 / (‖e x‖ ^ 2 + 1) ^ 2) * ((Pi.single i 1 : V I) ⬝ᵥ Pi.single j 1) =
    (4 / (1 + ∑ k, (x k) ^ 2) ^ 2) * (1 : Matrix I I ℝ) i j
  rw [hNorm, dotProduct_single_one, Matrix.one_apply, add_comm (∑ k, (x k) ^ 2)]
  simp [Pi.single_apply, eq_comm]

/-- The metric induced on the base of a coordinate tube. -/
def coordinateGeodesicTubeBaseMetric (g : V M → Matrix M M ℝ) (s : V J → V M) (y : V J) : Matrix J J ℝ :=
  Matrix.of fun i j => fderiv ℝ s y (Pi.single i 1) ⬝ᵥ (g (s y) *ᵥ fderiv ℝ s y (Pi.single j 1))

set_option maxHeartbeats 3000000 in
/-- An orthonormal normal frame and a stereographic angular chart produce
an actual geodesic collar with round limiting angular block, vanishing
initial mixed block, and an inverse-square scalar curvature bound. -/
theorem exists_coordinateStereographicNormalTube_with_limiting_blocks
    (g : V M → Matrix M M ℝ) {W : Set (V M)} (hW : IsOpen W)
    (s : V J → V M) (ν : V J → E →L[ℝ] V M) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (z₀ : Slice I J)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (hDim : 1 < Fintype.card I)
    (hp₀ : s (secondCoordinateProjection z₀) ∈ W)
    (hDet : IsUnit (g (s (secondCoordinateProjection z₀))).det)
    (hBaseDet : IsUnit (coordinateGeodesicTubeBaseMetric g s (secondCoordinateProjection z₀)).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) W)
    (hSymm : ∀ y ∈ W, ∀ i j, g y i j = g y j i)
    (hs : ∀ᶠ y in 𝓝 (secondCoordinateProjection z₀), ContDiffAt ℝ ∞ s y)
    (hFrame : ∀ᶠ y in 𝓝 (secondCoordinateProjection z₀), ContDiffAt ℝ ∞ ν y ∧
      (∀ u w : E, ν y u ⬝ᵥ (g (s y) *ᵥ ν y w) = ⟪u, w⟫_ℝ) ∧
      ∀ (u : E) (w : V J), ν y u ⬝ᵥ (g (s y) *ᵥ fderiv ℝ s y w) = 0) :
    ∃ (U : Set (Slice I J)) (ε β : ℝ) (Ψ : ℝ × Slice I J → V M × V M),
      IsOpen U ∧ z₀ ∈ U ∧ 0 < ε ∧ 0 < β ∧
      (∀ z ∈ U, Ψ (0, z) = (s (secondCoordinateProjection z), coordinateStereographicNormalVelocity v e ν z)) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ z ∈ U,
        ContDiffAt ℝ ∞ Ψ (t, z) ∧
        HasDerivAt (fun u => Ψ (u, z)) (coordinateGeodesicVectorField g (Ψ (t, z))) t ∧
        coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint t z) =
          collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint t z)) ∧
      (∀ᶠ r in 𝓝 0, r ≠ 0 →
        β / r ^ 2 < coordinateScalarCurvature (coordinateGeodesicSlicePullbackMetric g Ψ r)
          (coordinateChristoffel (coordinateGeodesicSlicePullbackMetric g Ψ r)) z₀) ∧
      (∀ᶠ z in 𝓝 z₀, ∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0) ∧
      (∀ᶠ z in 𝓝 z₀, ∀ i j,
        fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
          (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0) ∧
      (∀ᶠ z in 𝓝 z₀, ∀ i j,
        fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
          (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) =
        conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, z) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) =
        coordinateGeodesicTubeBaseMetric g s (secondCoordinateProjection z) i j := by
  let Q := secondCoordinateProjection (I := I) (J := J)
  let base : Slice I J → V M := s ∘ Q
  let n := coordinateStereographicNormalVelocity v e ν
  have hQT : Tendsto Q (𝓝 z₀) (𝓝 (Q z₀)) := Q.continuous.continuousAt
  have hS : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ s (Q z) := hQT.eventually hs
  have hFrame' : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ ν (Q z) ∧
      (∀ u w : E, ν (Q z) u ⬝ᵥ (g (s (Q z)) *ᵥ ν (Q z) w) = ⟪u, w⟫_ℝ) ∧
      ∀ (u : E) (w : V J), ν (Q z) u ⬝ᵥ (g (s (Q z)) *ᵥ fderiv ℝ s (Q z) w) = 0 :=
    hQT.eventually hFrame
  have hBaseSmooth : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ base z :=
    hS.mono fun z hz => hz.comp z Q.contDiff.contDiffAt
  have hNSmooth : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ n z :=
    hFrame'.mono fun z hz => coordinateStereographicNormalVelocity_contDiffAt hv e ν z hz.1
  have hUnit : ∀ᶠ z in 𝓝 z₀, n z ⬝ᵥ (g (base z) *ᵥ n z) = 1 ∧
      ∀ w : Slice I J, n z ⬝ᵥ (g (base z) *ᵥ fderiv ℝ base z w) = 0 := by
    filter_upwards [hS, hFrame'] with z hSz hFz
    let ξ := scaledStereographicEmbedding v (e (firstCoordinateProjection z))
    have hN : n z = ν (Q z) ξ := rfl
    have hDBase := (((hSz.differentiableAt (by simp)).hasFDerivAt).comp z Q.hasFDerivAt).fderiv
    refine ⟨?_, fun w => ?_⟩
    · change n z ⬝ᵥ (g (s (Q z)) *ᵥ n z) = 1
      rw [hN, hFz.2.1, real_inner_self_eq_norm_sq, scaledStereographicEmbedding_norm hv, one_pow]
    · change n z ⬝ᵥ (g (s (Q z)) *ᵥ fderiv ℝ base z w) = 0
      rw [hN, show fderiv ℝ base z = _ from hDBase]
      exact hFz.2.2 ξ (Q w)
  obtain ⟨U, ε, Ψ, hU, hz₀, hε, hInit, hFlow⟩ :=
    exists_coordinateUnitNormalGeodesicVariation g hW base n z₀ hp₀ hDet hg hSymm hBaseSmooth hNSmooth hUnit
  have hTime₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hProd : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), p ∈ Ioo (-ε) ε ×ˢ U :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds hTime₀) (hU.mem_nhds hz₀)
  have hSmooth : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p :=
    hProd.mono fun p hp => (hFlow p.1 hp.1 p.2 hp.2).1
  have hODE : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀),
      HasDerivAt (fun t => Ψ (t, p.2)) (coordinateGeodesicVectorField g (Ψ p)) p.1 :=
    hProd.mono fun p hp => (hFlow p.1 hp.1 p.2 hp.2).2.1
  have hPos : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), (Ψ p).1 ∈ W :=
    hProd.mono fun p hp => (hFlow p.1 hp.1 p.2 hp.2).2.2.1
  have hAS : ∀ᶠ z in 𝓝 z₀, (∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0) ∧
      ∀ j, coordinateGeodesicTangentDifferential Ψ j (0, z) = fderiv ℝ s (Q z) (Pi.single j 1) := by
    filter_upwards [hU.eventually_mem hz₀, hS] with z hz hSz
    exact coordinateGeodesicSliceDifferentials_at_initial_base Ψ s z
      ((hFlow 0 hTime₀ z hz).1.differentiableAt (by simp)) (hSz.differentiableAt (by simp))
      ((hU.eventually_mem hz).mono fun y hy => (congrArg Prod.fst (hInit y hy)).symm)
  have hNV := coordinateGeodesicAngularRadialDerivative_eq_initial_velocity g Ψ n z₀
    (hSmooth.mono fun _ h => h.of_le (by simp)) hODE
    ((hU.eventually_mem hz₀).mono fun z hz => (congrArg Prod.snd (hInit z hz)).symm)
  let b := coordinateGeodesicTubeBaseMetric g s
  have hBt : ∀ᶠ z in 𝓝 z₀, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, z) ⬝ᵥ
      (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = b (Q z) i j := by
    filter_upwards [hAS, hU.eventually_mem hz₀] with z hz hUz
    intro i j
    rw [hz.2 i, hz.2 j, hInit z hUz]
    rfl
  have hMix : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0 := by
    filter_upwards [hAS, hNV, hFrame', hU.eventually_mem hz₀] with z hz hNz hFz hUz
    intro i j
    rw [hNz i, hz.2 j, hInit z hUz,
      show fderiv ℝ n z (Pi.single (.inl i) 1) = _ from
        coordinateStereographicNormalVelocity_fderiv_angular hv e ν z i (hFz.1.differentiableAt (by simp))]
    exact hFz.2.2 _ _
  have hRound : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) =
        conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j := by
    filter_upwards [hNV, hFrame', hU.eventually_mem hz₀] with z hNz hFz hUz
    intro i j
    rw [hNz i, hNz j, hInit z hUz]
    exact coordinateStereographicNormalVelocity_angularGram_round g s hv e ν z he
      (hFz.1.differentiableAt (by simp)) hFz.2.1 i j
  obtain ⟨β, hβ, hScalar⟩ := coordinateGeodesicThinSlice_exists_positive_scalar_lower_bound
    g Ψ z₀ b hDim hSmooth (hPos.mono fun p hp i j => (hg i j (Ψ p).1 hp).contDiffAt (hW.mem_nhds hp))
    (hPos.mono fun p hp => hSymm (Ψ p).1 hp) (hAS.mono fun _ h => h.1) hMix hRound hBt hBaseDet
  refine ⟨U, ε, β, Ψ, hU, hz₀, hε, hβ, hInit, ?_, hScalar, hAS.mono (fun _ h => h.1), hMix, hRound, hBt⟩
  intro t ht z hz
  obtain ⟨hΨ, hDer, hΨW, hRadial, hMixed⟩ := hFlow t ht z hz
  refine ⟨hΨ, hDer, coordinateGeodesicCollarPullbackMetric_eq_collarCoordinateMetric g Ψ _ ?_ ?_ ?_ ?_⟩
  · simpa only [collarCoordinateComponents_point] using hΨ.differentiableAt (by simp)
  · simpa only [collarCoordinateComponents_point] using hSymm (Ψ (t, z)).1 hΨW
  · simpa only [collarCoordinateComponents_point] using hRadial
  · simpa only [collarCoordinateComponents_point] using hMixed


/-- An orthonormal normal frame and a stereographic angular chart produce
an actual geodesic collar with positive thin slices. -/
theorem exists_coordinateStereographicNormalTube
    (g : V M → Matrix M M ℝ) {W : Set (V M)} (hW : IsOpen W)
    (s : V J → V M) (ν : V J → E →L[ℝ] V M) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (z₀ : Slice I J)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (hDim : 1 < Fintype.card I)
    (hp₀ : s (secondCoordinateProjection z₀) ∈ W)
    (hDet : IsUnit (g (s (secondCoordinateProjection z₀))).det)
    (hBaseDet : IsUnit (coordinateGeodesicTubeBaseMetric g s (secondCoordinateProjection z₀)).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) W)
    (hSymm : ∀ y ∈ W, ∀ i j, g y i j = g y j i)
    (hs : ∀ᶠ y in 𝓝 (secondCoordinateProjection z₀), ContDiffAt ℝ ∞ s y)
    (hFrame : ∀ᶠ y in 𝓝 (secondCoordinateProjection z₀), ContDiffAt ℝ ∞ ν y ∧
      (∀ u w : E, ν y u ⬝ᵥ (g (s y) *ᵥ ν y w) = ⟪u, w⟫_ℝ) ∧
      ∀ (u : E) (w : V J), ν y u ⬝ᵥ (g (s y) *ᵥ fderiv ℝ s y w) = 0) :
    ∃ (U : Set (Slice I J)) (ε β : ℝ) (Ψ : ℝ × Slice I J → V M × V M),
      IsOpen U ∧ z₀ ∈ U ∧ 0 < ε ∧ 0 < β ∧
      (∀ z ∈ U, Ψ (0, z) = (s (secondCoordinateProjection z), coordinateStereographicNormalVelocity v e ν z)) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ z ∈ U,
        ContDiffAt ℝ ∞ Ψ (t, z) ∧
        HasDerivAt (fun u => Ψ (u, z)) (coordinateGeodesicVectorField g (Ψ (t, z))) t ∧
        coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint t z) =
          collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint t z)) ∧
      ∀ᶠ r in 𝓝 0, r ≠ 0 →
        β / r ^ 2 < coordinateScalarCurvature (coordinateGeodesicSlicePullbackMetric g Ψ r)
          (coordinateChristoffel (coordinateGeodesicSlicePullbackMetric g Ψ r)) z₀ := by
  obtain ⟨U, ε, β, Ψ, hU, hz, hε, hβ, hInit, hFlow, hScalar, _, _, _, _⟩ :=
    exists_coordinateStereographicNormalTube_with_limiting_blocks g hW s ν hv e z₀
      he hDim hp₀ hDet hBaseDet hg hSymm hs hFrame
  exact ⟨U, ε, β, Ψ, hU, hz, hε, hβ, hInit, hFlow, hScalar⟩

end

end Uniruledness.AbelianCover
