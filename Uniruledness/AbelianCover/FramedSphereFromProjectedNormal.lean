import Uniruledness.AbelianCover.SmoothSphereProjectedNormalFrame
import Uniruledness.AbelianCover.FramedSphereNormalTube
import Uniruledness.AbelianCover.InducedRiemannianMetric

/-! A smooth projected normal frame lifts through an ambient Euclidean
immersion to a smooth orthonormal normal frame for its induced metric. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function InnerProductSpace Metric Set Submodule
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {J M F : Type} [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (J → ℝ) M] [IsManifold 𝓘(ℝ, J → ℝ) ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev Model (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := 𝓘(ℝ, X)
private abbrev C (J : Type) := EuclideanSpace ℝ J
private abbrev D := C (Fin 3)
private abbrev S := sphere (0 : D) 1
private abbrev Ambient (J : Type) := J → ℝ
local instance projectedNormalTwoSphereFinrank : Fact (Module.finrank ℝ D = 2 + 1) := ⟨by simp [D, C]⟩

private def modelHilbertEquiv : C J ≃L[ℝ] Ambient J :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)

private def nativeImmersionLift (e : M → F) (x : M) : F →L[ℝ] TangentSpace (Model (Ambient J)) x :=
  (modelHilbertEquiv (J := J)).toContinuousLinearMap.comp
    (euclideanGramLeftInverse ((mvfderiv (Model (Ambient J)) e x).comp
      (modelHilbertEquiv (J := J)).toContinuousLinearMap))

omit [DecidableEq J] [IsManifold 𝓘(ℝ, J → ℝ) ∞ M] in
private theorem nativeImmersionLift_right_inverse (e : M → F)
    (hInj : ∀ x, Injective (mvfderiv (Model (Ambient J)) e x)) (x : M) {v : F}
    (hv : v ∈ (mvfderiv (Model (Ambient J)) e x).toLinearMap.range) :
    mvfderiv (Model (Ambient J)) e x (nativeImmersionLift e x v) = v := by
  let L := modelHilbertEquiv (J := J)
  let R := (mvfderiv (Model (Ambient J)) e x).comp L.toContinuousLinearMap
  have hR : Injective R := (hInj x).comp L.injective
  obtain ⟨w, hw⟩ := hv
  have hMem : v ∈ R.toLinearMap.range :=
    ⟨L.symm (show Ambient J from w),
      (congrArg (fun y : Ambient J => mvfderiv (Model (Ambient J)) e x y)
        (L.apply_symm_apply (show Ambient J from w))).trans hw⟩
  exact apply_euclideanGramLeftInverse_of_mem_range R hR hMem

omit [DecidableEq J] in
private theorem nativeChart_derivative_inverse_comp (a x : M)
    (hx : x ∈ (chartAt (Ambient J) a).source) :
    let c := chartAt (Ambient J) a
    let A : Ambient J →L[ℝ] Ambient J := mfderiv (Model (Ambient J)) (Model (Ambient J)) c x
    let B : Ambient J →L[ℝ] Ambient J := mfderiv (Model (Ambient J)) (Model (Ambient J)) c.symm (c x)
    A.comp B = ContinuousLinearMap.id ℝ (Ambient J) := by
  have hx' : x ∈ (extChartAt (Model (Ambient J)) a).source := by rwa [extChartAt_source]
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := Model (Ambient J)) hx'
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, range_id, mfderivWithin_univ] at h
  exact h

set_option maxHeartbeats 3600000 in
private theorem nativeChart_derivative_lift (e : M → F)
    (he : ContMDiff (Model (Ambient J)) (Model F) ∞ e)
    (hInj : ∀ x, Injective (mvfderiv (Model (Ambient J)) e x))
    (a x : M) (hx : x ∈ (chartAt (Ambient J) a).source) {v : F}
    (hv : v ∈ (mvfderiv (Model (Ambient J)) e x).toLinearMap.range) :
    let c := chartAt (Ambient J) a
    let L := modelHilbertEquiv (J := J)
    let A := (fderiv ℝ (e ∘ c.symm) (c x)).comp L.toContinuousLinearMap
    (mfderiv (Model (Ambient J)) (Model (Ambient J)) c x) (nativeImmersionLift e x v) =
      L (euclideanGramLeftInverse A v) := by
  intro c L A
  let Cinv : Ambient J →L[ℝ] Ambient J := mfderiv (Model (Ambient J)) (Model (Ambient J)) c.symm (c x)
  let Cchart : Ambient J →L[ℝ] Ambient J := mfderiv (Model (Ambient J)) (Model (Ambient J)) c x
  have hCC : Cchart.comp Cinv = ContinuousLinearMap.id ℝ (Ambient J) :=
    nativeChart_derivative_inverse_comp a x hx
  have hInjC : Injective Cinv :=
    (show LeftInverse Cchart Cinv from fun z => DFunLike.congr_fun hCC z).injective
  have hSurjC : Surjective Cinv := LinearMap.injective_iff_surjective.mp hInjC
  have hInv : MDifferentiableAt (Model (Ambient J)) (Model (Ambient J)) c.symm (c x) :=
    ((contMDiffOn_chart_symm (I := Model (Ambient J)) (n := ∞) (x := a) _ (c.map_source hx)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have hD : fderiv ℝ (e ∘ c.symm) (c x) = (mvfderiv (Model (Ambient J)) e x).comp Cinv := by
    ext w
    have h := mvfderiv_comp_apply_of_eq (c x) ((he x).mdifferentiableAt (by simp)) hInv
      (c.left_inv hx) (show TangentSpace (Model (Ambient J)) (c x) from w)
    rw [mvfderiv_eq_fderiv] at h
    exact h
  have hAeq : A = ((mvfderiv (Model (Ambient J)) e x).comp Cinv).comp L.toContinuousLinearMap :=
    congrArg (fun B : Ambient J →L[ℝ] F => B.comp L.toContinuousLinearMap) hD
  have hA : Injective A := by
    rw [hAeq]
    exact ((hInj x).comp hInjC).comp L.injective
  have hRange : v ∈ A.toLinearMap.range := by
    obtain ⟨w, hw⟩ := hv
    obtain ⟨y, hy⟩ := hSurjC (show Ambient J from w)
    refine ⟨L.symm y, ?_⟩
    change A (L.symm y) = v
    rw [hAeq]
    change mvfderiv (Model (Ambient J)) e x (Cinv (L (L.symm y))) = v
    have hl := L.apply_symm_apply y
    exact (congrArg (fun z : Ambient J => mvfderiv (Model (Ambient J)) e x (Cinv z)) hl).trans
      ((congrArg (fun z : Ambient J => mvfderiv (Model (Ambient J)) e x z) hy).trans hw)
  have hLift : nativeImmersionLift e x v = Cinv (L (euclideanGramLeftInverse A v)) := by
    apply hInj x
    rw [nativeImmersionLift_right_inverse e hInj x hv]
    exact (apply_euclideanGramLeftInverse_of_mem_range A hA hRange).symm.trans
      (DFunLike.congr_fun hAeq (euclideanGramLeftInverse A v))
  rw [hLift]
  exact DFunLike.congr_fun hCC (L (euclideanGramLeftInverse A v))

private theorem continuousDifferentiable_orthonormalFrameSynthesis
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    {r : ℕ} {n : sphere (0 : A) 1 → Fin r → F} (hn : ∀ j, ContMDiff (𝓡 m) (Model F) ∞ (fun y => n y j))
    (hO : ∀ y, Orthonormal ℝ (n y)) :
    ContMDiff (𝓡 m) (Model (C (Fin r) →L[ℝ] F)) ∞
      (fun y => (orthonormalFrameSynthesis (n y) (hO y)).toContinuousLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  let Φ : (Fin r → F) →ₗ[ℝ] (C (Fin r) →L[ℝ] F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hd : ContMDiff (𝓡 m) (Model (Fin r → F)) ∞ n := contMDiff_pi_module_iff.mpr hn
  apply (Φ.toContinuousLinearMap.contDiff.contMDiff.comp hd).congr
  intro y
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro j
  change orthonormalFrameSynthesis (n y) (hO y) (b j) = (b.constr ℝ (n y)) (b j)
  rw [b.constr_basis, orthonormalFrameSynthesis_apply]
  simp [b, ite_smul]

set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift a smooth orthonormal projected normal frame to the genuine
native normal frame used by the normal exponential tube construction. -/
def framedSphereNormalEmbedding_of_projectedFrame
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    {r : ℕ} {s : sphere (0 : A) 1 → M} (hs : ContMDiff (𝓡 m) (Model (Ambient J)) ∞ s)
    (hsInj : Injective s) (hsImm : ∀ y, Injective (mfderiv (𝓡 m) (Model (Ambient J)) s y))
    {e : M → F} (he : ContMDiff (Model (Ambient J)) (Model F) ∞ e)
    (heInj : ∀ x, Injective (mvfderiv (Model (Ambient J)) e x))
    (n : sphere (0 : A) 1 → Fin r → F) (hn : ∀ j, ContMDiff (𝓡 m) (Model F) ∞ (fun y => n y j))
    (hON : ∀ y, Orthonormal ℝ (n y))
    (hN : ∀ y, Submodule.span ℝ (range (n y)) ≤ (mvfderiv (Model (Ambient J)) e (s y)).toLinearMap.range ⊓
      (mvfderiv (𝓡 m) (e ∘ s) y).toLinearMap.rangeᗮ) :
    FramedSphereNormalEmbedding (inducedInnerProductRiemannianMetric e he heInj) A (C (Fin r)) m := by
  let Φ (y : sphere (0 : A) 1) := orthonormalFrameSynthesis (n y) (hON y)
  let N (y : sphere (0 : A) 1) : C (Fin r) →L[ℝ] TangentSpace (Model (Ambient J)) (s y) :=
    (nativeImmersionLift e (s y)).comp (Φ y).toContinuousLinearMap
  have hNI (y : sphere (0 : A) 1) (v : C (Fin r)) :
      Φ y v ∈ (mvfderiv (Model (Ambient J)) e (s y)).toLinearMap.range ⊓
        (mvfderiv (𝓡 m) (e ∘ s) y).toLinearMap.rangeᗮ :=
    hN y (orthonormalFrameSynthesis_mem_span _ _ _)
  have hLift (y : sphere (0 : A) 1) (v : C (Fin r)) :
      mvfderiv (Model (Ambient J)) e (s y) (N y v) = Φ y v :=
    nativeImmersionLift_right_inverse e heInj (s y) (hNI y v).1
  refine { embedding := s, injective := hsInj, smooth := hs, immersion := hsImm, normal := N
           orthonormal := ?_, orthogonal := ?_, normal_smooth := ?_ }
  · intro y v w
    change ⟪mvfderiv (Model (Ambient J)) e (s y) (N y v),
      mvfderiv (Model (Ambient J)) e (s y) (N y w)⟫_ℝ = _
    rw [hLift, hLift, (Φ y).inner_map_map]
  · intro y v w
    change ⟪mvfderiv (Model (Ambient J)) e (s y) (N y v),
      mvfderiv (Model (Ambient J)) e (s y) (mfderiv (𝓡 m) (Model (Ambient J)) s y w)⟫_ℝ = 0
    rw [hLift]
    have hC := mvfderiv_comp y ((he (s y)).mdifferentiableAt (by simp)) ((hs y).mdifferentiableAt (by simp))
    have hW : mvfderiv (𝓡 m) (e ∘ s) y w =
        mvfderiv (Model (Ambient J)) e (s y) (mfderiv (𝓡 m) (Model (Ambient J)) s y w) :=
      DFunLike.congr_fun hC w
    exact (congrArg (fun a : F => ⟪Φ y v, a⟫_ℝ) hW).symm.trans
      (inner_left_of_mem_orthogonal
        (show mvfderiv (𝓡 m) (e ∘ s) y w ∈ (mvfderiv (𝓡 m) (e ∘ s) y).toLinearMap.range from ⟨w, rfl⟩)
        (hNI y v).2)
  · intro a p z hz hSrc
    let c := chartAt (Ambient J) a
    let b := surgeryCylinderSphereChart (k := m) p
    let L := modelHilbertEquiv (J := J)
    let φ (y : Fin m → ℝ) := (fderiv ℝ (e ∘ c.symm) (c (s (b.symm y)))).comp L.toContinuousLinearMap
    have hb := (surgeryCylinderSphereChart_smooth (k := m) p).2.contMDiffAt (b.open_target.mem_nhds hz)
    have hC := (contMDiffOn_chart (I := Model (Ambient J)) (n := ∞) (x := a) _ hSrc).contMDiffAt
      (c.open_source.mem_nhds hSrc)
    have hSChart : ContMDiffAt (Model (Fin m → ℝ)) (Model (Ambient J)) ∞ (s ∘ b.symm) z :=
      (hs (b.symm z)).comp z hb
    have hIn : ContMDiffAt (Model (Fin m → ℝ)) (Model (Ambient J)) ∞ (c ∘ s ∘ b.symm) z :=
      hC.comp z hSChart
    have hE : ContDiffAt ℝ ∞ (e ∘ c.symm) (c (s (b.symm z))) := by
      have hBox := (contMDiffOn_chart_symm (I := Model (Ambient J)) (n := ∞) (x := a) _
        (c.map_source hSrc)).contMDiffAt (c.open_target.mem_nhds (c.map_source hSrc))
      exact ((he _).comp _ hBox).contDiffAt
    have hφ : ContDiffAt ℝ ∞ φ z :=
      ((hE.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp z hIn.contDiffAt).clm_comp contDiffAt_const
    have hφInj : Injective (φ z) := by
      let y := s (b.symm z)
      have hInv := ((contMDiffOn_chart_symm (I := Model (Ambient J)) (n := ∞) (x := a) _
        (c.map_source hSrc)).contMDiffAt (c.open_target.mem_nhds (c.map_source hSrc))).mdifferentiableAt (by simp)
      have hQ : fderiv ℝ (e ∘ c.symm) (c y) = (mvfderiv (Model (Ambient J)) e y).comp
          (mfderiv (Model (Ambient J)) (Model (Ambient J)) c.symm (c y)) := by
        ext w
        have h := mvfderiv_comp_apply_of_eq (c y) ((he y).mdifferentiableAt (by simp)) hInv
          (c.left_inv hSrc) (show TangentSpace (Model (Ambient J)) (c y) from w)
        rw [mvfderiv_eq_fderiv] at h
        exact h
      let A₁ : Ambient J →L[ℝ] Ambient J := mfderiv (Model (Ambient J)) (Model (Ambient J)) c y
      let A₂ : Ambient J →L[ℝ] Ambient J := mfderiv (Model (Ambient J)) (Model (Ambient J)) c.symm (c y)
      have hInvChart : A₁.comp A₂ = ContinuousLinearMap.id ℝ (Ambient J) :=
        nativeChart_derivative_inverse_comp a y hSrc
      have hInjChart : Injective A₂ :=
        (show LeftInverse A₁ A₂ from fun t => DFunLike.congr_fun hInvChart t).injective
      change Injective ((fderiv ℝ (e ∘ c.symm) (c y)).comp L.toContinuousLinearMap)
      rw [hQ]
      exact ((heInj y).comp hInjChart).comp L.injective
    have hΦ := continuousDifferentiable_orthonormalFrameSynthesis hn hON
    have hFrame := ((hΦ (b.symm z)).comp z hb).contDiffAt
    have hLeft := (contMDiffAt_euclideanGramLeftInverse hφ.contMDiffAt hφInj).contDiffAt
    have hConst : ContDiffAt ℝ ∞ (fun _ : Fin m → ℝ => L.toContinuousLinearMap) z := contDiffAt_const
    have hSmooth := (hConst.clm_comp hLeft).clm_comp hFrame
    apply hSmooth.congr_of_eventuallyEq
    have hEventually (g : M → Prop) : (∀ᶠ y in 𝓝 (s (b.symm z)), g y) →
        ∀ᶠ t in 𝓝 z, g (s (b.symm t)) :=
      fun h => (hSChart.continuousAt.tendsto.eventually h)
    filter_upwards [hEventually (fun y => y ∈ c.source) (c.open_source.eventually_mem hSrc)] with t ht
    apply ContinuousLinearMap.ext
    intro v
    exact nativeChart_derivative_lift e he heInj a (s (b.symm t)) ht (hNI (b.symm t) v).1

set_option maxHeartbeats 4800000 in
/-- A smooth embedded two-sphere whose pulled-back ambient tangent
space is framed has a smooth framed normal tube, when its normal
rank is at least three. -/
theorem sphereEmbedding_exists_framed_normal_tube
    [T2Space M] {r : ℕ} (hr : 3 ≤ r) (hRank : 2 + r = Fintype.card J)
    (p : S) {s : S → M} (hs : ContMDiff (𝓡 2) (Model (Ambient J)) ∞ s)
    (hsInj : Injective s) (hsImm : ∀ y, Injective (mfderiv (𝓡 2) (Model (Ambient J)) s y))
    {e : M → F} (he : ContMDiff (Model (Ambient J)) (Model F) ∞ e)
    (heInj : ∀ x, Injective (mvfderiv (Model (Ambient J)) e x))
    (frame : C(S, Fin (r + 2) → F)) (hFrame : ∀ y, Orthonormal ℝ (frame y))
    (hSpan : ∀ y, Submodule.span ℝ (range (frame y)) = (mvfderiv (Model (Ambient J)) e (s y)).toLinearMap.range) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (S × C (Fin r)) M,
      tube.source = univ ×ˢ ball (0 : C (Fin r)) R ∧ (∀ y, tube (y, 0) = s y) ∧
      ContMDiffOn ((𝓡 2).prod (Model (C (Fin r)))) (Model (Ambient J)) ∞ tube tube.source ∧
      ContMDiffOn (Model (Ambient J)) ((𝓡 2).prod (Model (C (Fin r)))) ∞ tube.symm tube.target := by
  obtain ⟨n, hn, hN, hSpanN⟩ := sphereImmersion_has_smooth_projected_normal_frame
    hr p hs hsImm he heInj frame hFrame hSpan
  let A := framedSphereNormalEmbedding_of_projectedFrame hs hsInj hsImm he heInj n hn hN
    (fun y => (hSpanN y).le)
  obtain ⟨R, hR, tube, ht, hZero, hSmooth, hInv, _⟩ :=
    A.exists_normalTube p (by simpa [C] using hRank)
  exact ⟨R, hR, tube, ht, hZero, hSmooth, hInv⟩

/-- A smooth embedded sphere with a continuous frame of its
projected normal bundle has a smooth framed normal tube. -/
theorem sphereEmbedding_exists_framed_normal_tube_of_normal_frame
    [T2Space M]
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m r : ℕ} [Fact (Module.finrank ℝ A = m + 1)] (hRank : m + r = Fintype.card J)
    (p : sphere (0 : A) 1) {s : sphere (0 : A) 1 → M} (hs : ContMDiff (𝓡 m) (Model (Ambient J)) ∞ s)
    (hsInj : Injective s) (hsImm : ∀ y, Injective (mfderiv (𝓡 m) (Model (Ambient J)) s y))
    {e : M → F} (he : ContMDiff (Model (Ambient J)) (Model F) ∞ e)
    (heInj : ∀ x, Injective (mvfderiv (Model (Ambient J)) e x))
    (frame : C(sphere (0 : A) 1, Fin r → F)) (hFrame : ∀ y, Orthonormal ℝ (frame y))
    (hSpan : ∀ y, Submodule.span ℝ (range (frame y)) =
      (mvfderiv (Model (Ambient J)) e (s y)).toLinearMap.range ⊓
      (mvfderiv (𝓡 m) (e ∘ s) y).toLinearMap.rangeᗮ) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (sphere (0 : A) 1 × C (Fin r)) M,
      tube.source = univ ×ˢ ball (0 : C (Fin r)) R ∧ (∀ y, tube (y, 0) = s y) ∧
      ContMDiffOn ((𝓡 m).prod (Model (C (Fin r)))) (Model (Ambient J)) ∞ tube tube.source ∧
      ContMDiffOn (Model (Ambient J)) ((𝓡 m).prod (Model (C (Fin r)))) ∞ tube.symm tube.target := by
  obtain ⟨n, hn, hN, hSpanN⟩ :=
    sphereImmersion_smooth_projected_normal_frame_of_continuous hs hsImm he heInj frame hFrame hSpan
  let A' := framedSphereNormalEmbedding_of_projectedFrame hs hsInj hsImm he heInj n hn hN
    (fun y => (hSpanN y).le)
  obtain ⟨R, hR, tube, ht, hZero, hSmooth, hInv, _⟩ :=
    A'.exists_normalTube p (by simpa [C] using hRank)
  exact ⟨R, hR, tube, ht, hZero, hSmooth, hInv⟩

end

end Uniruledness.AbelianCover
