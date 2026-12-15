import Uniruledness.AbelianCover.MatchedRiemannianMetricGluing
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Passing from equality on native tangent vectors to equality in charts. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (I → ℝ) M] [ChartedSpace (I → ℝ) N]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ N]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev Metric (I : Type*) [Fintype I] (P : Type*) [TopologicalSpace P] [ChartedSpace (I → ℝ) P]
    [IsManifold (Model I) ∞ P] := ContMDiffRiemannianMetric (Model I) ∞ (V (I := I)) (TangentSpace (M := P) (Model I))

omit [DecidableEq I] in
private theorem realChart_inverse_mfderiv (p : M) (x : V (I := I))
    (hx : x ∈ (chartAt (V (I := I)) p).target) :
    let q := (chartAt (V (I := I)) p).symm x
    mfderiv (Model I) (Model I) (chartAt (V (I := I)) p).symm x = tangentCoordChange (Model I) p q q := by
  let c := chartAt (V (I := I)) p
  let q := c.symm x
  have hd : MDifferentiableAt (Model I) (Model I) c.symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
  have hBase : extChartAt (Model I) p q = x := c.right_inv hx
  change mfderiv (Model I) (Model I) c.symm x = _
  rw [hd.mfderiv_abuse, tangentCoordChange_def, hBase]
  simp only [writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, extChartAt_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm, id_eq,
    show (OpenPartialHomeomorph.refl (V (I := I)) : V (I := I) → V (I := I)) = id from rfl]
  rfl

/-- A coordinate matrix in a chosen linear basis pairs the actual
tangent vectors given by the derivative of the inverse chart. -/
theorem riemannianMetricCoordinateMatrix_pair_of_chartInverse
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
    [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace (M := P) 𝓘(ℝ, E)))
    (p : P) (B : (I → ℝ) ≃L[ℝ] E) (x v w : I → ℝ)
    (hx : B x ∈ (chartAt E p).target) :
    let c := chartAt E p
    let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (B x)
    v ⬝ᵥ (riemannianMetricCoordinateMatrix G p B x *ᵥ w) =
      G.inner (c.symm (B x)) (D (B v)) (D (B w)) := by
  let c := chartAt E p
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (B x)
  rw [riemannianMetricCoordinateMatrix_pair]
  change tangentMetricChartForm G p (c.symm (B x)) (B v) (B w) =
    G.inner (c.symm (B x)) (D (B v)) (D (B w))
  have hD := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) (c.map_target hx)
  have hT := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) (c.map_target hx)
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, mfderivWithin_univ, Function.id_comp, Function.comp_id] at hD
  rw [show chartAt E p (c.symm (B x)) = B x from c.right_inv hx] at hD
  rw [tangentMetricChartForm_apply G p (c.symm (B x)) (c.map_target hx)]
  have hC : tangentCoordChange 𝓘(ℝ, E) p (c.symm (B x)) (c.symm (B x)) = D := hT.symm.trans hD
  rw [hC]

/-- The preferred coordinate matrix pairs vectors by applying the
derivative of the inverse chart and evaluating the native metric. -/
theorem realMetricCoordinateMatrix_pair_chartInverse (G : Metric I M)
    (p : M) (x v w : V (I := I)) (hx : x ∈ (chartAt (V (I := I)) p).target) :
    let c := chartAt (V (I := I)) p
    let D := mfderiv (Model I) (Model I) c.symm x
    v ⬝ᵥ (riemannianPreferredChartMatrix G p x *ᵥ w) = G.inner (c.symm x) (D v) (D w) := by
  exact riemannianMetricCoordinateMatrix_pair_of_chartInverse G p
    (ContinuousLinearEquiv.refl ℝ (V (I := I))) x v w hx

/-- A native tangent isometry gives the pullback relation in any charts
covering the two points. -/
theorem riemannianPreferredChartMatrix_pullback_of_tangent_isometry
    {J : Type*} [Fintype J] [DecidableEq J]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (J → ℝ) Q] [IsManifold (Model J) ∞ Q]
    (G₀ : Metric I M) (G₁ : Metric J Q) (e : M → Q) (p : M) (p' : Q) (x : V (I := I))
    (hx : x ∈ (chartAt (V (I := I)) p).target)
    (hy : e ((chartAt (V (I := I)) p).symm x) ∈ (chartAt (V (I := J)) p').source)
    (he : MDifferentiableAt (Model I) (Model J) e ((chartAt (V (I := I)) p).symm x))
    (hIso : let q := (chartAt (V (I := I)) p).symm x
      let L := mfderiv (Model I) (Model J) e q;
      ∀ u w, G₁.inner (e q) (L u) (L w) = G₀.inner q u w) :
    riemannianPreferredChartMatrix G₀ p x =
      coordinateMetricPullback (riemannianPreferredChartMatrix G₁ p')
        ((chartAt (V (I := J)) p') ∘ e ∘ (chartAt (V (I := I)) p).symm) x := by
  let c := chartAt (V (I := I)) p
  let d := chartAt (V (I := J)) p'
  let q := c.symm x
  let y := d (e q)
  let A : V (I := I) →L[ℝ] V (I := I) := mfderiv (Model I) (Model I) c.symm x
  let B : V (I := I) →L[ℝ] V (I := J) := mfderiv (Model I) (Model J) e q
  let C : V (I := J) →L[ℝ] V (I := J) := mfderiv (Model J) (Model J) d (e q)
  let D : V (I := J) →L[ℝ] V (I := J) := mfderiv (Model J) (Model J) d.symm y
  let F := d ∘ e ∘ c.symm
  have hc' : MDifferentiableAt (Model I) (Model I) c.symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
  have hd : MDifferentiableAt (Model J) (Model J) d (e q) := mdifferentiableAt_atlas (chart_mem_atlas _ _) hy
  have hMF : mfderiv (Model I) (Model J) F x = C.comp (B.comp A) := by
    change mfderiv (Model I) (Model J) (d ∘ e ∘ c.symm) x = _
    rw [mfderiv_comp x hd (he.comp x hc'), mfderiv_comp x he hc']
    rfl
  have hF : fderiv ℝ F x = C.comp (B.comp A) := (mfderiv_eq_fderiv (f := F) (x := x)).symm.trans hMF
  have hy' : y ∈ d.target := d.map_source hy
  have hDC (v : V (I := J)) : D (C v) = v := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := Model J)
      (x := p') (y := e q) (by simpa only [extChartAt_source] using hy)
    have h' : D.comp C = ContinuousLinearMap.id ℝ (V (I := J)) := by
      simp only [range_id, mfderivWithin_univ, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at h
      exact h
    exact congrArg (fun L : V (I := J) →L[ℝ] V (I := J) => L v) h'
  ext i j
  rw [coordinateMetricPullback_apply]
  change riemannianPreferredChartMatrix G₀ p x i j =
    (fderiv ℝ F x (Pi.single i 1)) ⬝ᵥ (riemannianPreferredChartMatrix G₁ p' y *ᵥ fderiv ℝ F x (Pi.single j 1))
  have hPair : ((Pi.single i 1 : V (I := I)) ⬝ᵥ
        (riemannianPreferredChartMatrix G₀ p x *ᵥ Pi.single j 1)) =
      (riemannianPreferredChartMatrix G₀ p x) i j := by
    rw [single_one_dotProduct, Matrix.mulVec_single_one]
    rfl
  rw [← hPair, hF, realMetricCoordinateMatrix_pair_chartInverse G₀ p x _ _ hx,
    realMetricCoordinateMatrix_pair_chartInverse G₁ p' y _ _ hy']
  change G₀.inner q (A (Pi.single i 1)) (A (Pi.single j 1)) =
    G₁.inner (d.symm y) (D (C (B (A (Pi.single i 1))))) (D (C (B (A (Pi.single j 1)))))
  rw [show d.symm y = e q from d.left_inv hy, hDC, hDC]
  exact (hIso (A (Pi.single i 1)) (A (Pi.single j 1))).symm

private theorem liftedChart_isometry_pullback {P : Type*} [TopologicalSpace P]
    {f : M → P} {g : N → P} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (G₀ : Metric I M) (G₁ : Metric I N) (e : OpenPartialHomeomorph M N)
    (hEq : ∀ q r, f q = g r ↔ q ∈ e.source ∧ e q = r)
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (hIso : ∀ q ∈ e.source, ∀ u w, G₁.inner (e q)
      ((mfderiv (Model I) (Model I) e q) u) ((mfderiv (Model I) (Model I) e q) w) = G₀.inner q u w)
    (p : M) (p' : N) (x : V (I := I)) :
    let c := (chartAt (V (I := I)) p).lift_openEmbedding hf;
    let d := (chartAt (V (I := I)) p').lift_openEmbedding hg;
    x ∈ (c.symm.trans d).source →
      riemannianPreferredChartMatrix G₀ p x =
        coordinateMetricPullback (riemannianPreferredChartMatrix G₁ p') (c.symm.trans d) x := by
  let c₀ := chartAt (V (I := I)) p
  let d₀ := chartAt (V (I := I)) p'
  let c := c₀.lift_openEmbedding hf
  let d := d₀.lift_openEmbedding hg
  let H := c.symm.trans d
  let F := d₀ ∘ e ∘ c₀.symm
  change x ∈ H.source → riemannianPreferredChartMatrix G₀ p x =
    coordinateMetricPullback (riemannianPreferredChartMatrix G₁ p') H x
  intro hx
  have hData (y : V (I := I)) (hy : y ∈ H.source) :
      y ∈ c₀.target ∧ c₀.symm y ∈ e.source ∧ e (c₀.symm y) ∈ d₀.source ∧ H y = F y := by
    have hyt : y ∈ c₀.target := hy.1
    have hyS : f (c₀.symm y) ∈ d.source := hy.2
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hyS
    obtain ⟨r, hr, hrEq⟩ := hyS
    obtain ⟨hq, hr'⟩ := (hEq (c₀.symm y) r).mp hrEq.symm
    refine ⟨hyt, hq, hr'.symm ▸ hr, ?_⟩
    change d (f (c₀.symm y)) = d₀ (e (c₀.symm y))
    rw [← hrEq, hr', OpenPartialHomeomorph.lift_openEmbedding_apply]
  obtain ⟨hxt, hxE, hyD, _⟩ := hData x hx
  have hGerm : H =ᶠ[𝓝 x] F := (H.open_source.eventually_mem hx).mono fun y hy => (hData y hy).2.2.2
  have hDerivative : MDifferentiableAt (Model I) (Model I) e (c₀.symm x) :=
    (he.contMDiffAt (e.open_source.mem_nhds hxE)).mdifferentiableAt (by simp)
  have hF := riemannianPreferredChartMatrix_pullback_of_tangent_isometry G₀ G₁ e p p' x hxt hyD
    hDerivative (hIso _ hxE)
  refine hF.trans ?_
  simp only [coordinateMetricPullback, coordinateJacobianMatrix, hGerm.fderiv_eq, hGerm.self_of_nhds]
  rfl

/-- Native tangent agreement on an overlap suffices to glue the two
PSC metrics. The inverse agreement follows from the derivative of the
overlap inverse. -/
theorem exists_matchedOpenOverlap_positiveRiemannianMetric_of_tangent_isometry
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (he' : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target)
    (G₀ : Metric I M) (G₁ : Metric I N)
    (hG₀ : ∀ p : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ p) (chartAt (V (I := I)) p p))
    (hG₁ : ∀ p : N, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₁ p) (chartAt (V (I := I)) p p))
    (hIso : ∀ q ∈ e.source, ∀ u w, G₁.inner (e q)
      ((mfderiv (Model I) (Model I) e q) u) ((mfderiv (Model I) (Model I) e q) w) = G₀.inner q u w) :
    letI := openOverlapChartedSpace (E := V (I := I)) e
    letI := openOverlapGlue_isManifold e he he'
    ∃ G : Metric I (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (V (I := I)) q q) := by
  have hIso' (y : N) (hy : y ∈ e.target) (u w : TangentSpace (Model I) y) :
      G₀.inner (e.symm y) ((mfderiv (Model I) (Model I) e.symm y) u)
        ((mfderiv (Model I) (Model I) e.symm y) w) = G₁.inner y u w := by
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    have hDe : MDifferentiableAt (Model I) (Model I) e x :=
      (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hDi : MDifferentiableAt (Model I) (Model I) e.symm y :=
      (he'.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hID : (e : M → N) ∘ e.symm =ᶠ[𝓝 y] id :=
      (e.open_target.eventually_mem hy).mono fun y' hy' => e.right_inv hy'
    let L : V (I := I) →L[ℝ] V (I := I) := mfderiv (Model I) (Model I) e x
    let R : V (I := I) →L[ℝ] V (I := I) := mfderiv (Model I) (Model I) e.symm y
    have hComp : L.comp R = ContinuousLinearMap.id ℝ (V (I := I)) := by
      have h := mfderiv_comp y (f := (e.symm : N → M)) (g := (e : M → N)) hDe hDi
      rw [hID.mfderiv_eq, mfderiv_id] at h
      exact h.symm
    have hAt (v : TangentSpace (Model I) y) :
        L (R v) = v :=
      congrArg (fun L : V (I := I) →L[ℝ] V (I := I) => L v) hComp
    rw [← hIso x hx]
    change G₁.inner (e x) (L (R u)) (L (R w)) = _
    rw [hAt, hAt, e.right_inv hy]
  have hRel (y : N) (x : M) :
      openOverlapGlueInr e y = openOverlapGlueInl e x ↔ y ∈ e.target ∧ e.symm y = x := by
    rw [eq_comm, openOverlapGlueInl_eq_inr_iff]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨e.map_source hx, e.left_inv hx⟩
    · rintro ⟨hy, rfl⟩
      exact ⟨e.map_target hy, e.right_inv hy⟩
  exact exists_matchedOpenOverlap_positiveRiemannianMetric e he he' G₀ G₁ hG₀ hG₁
    (liftedChart_isometry_pullback (openOverlapGlueInl_isOpenEmbedding e) (openOverlapGlueInr_isOpenEmbedding e)
      G₀ G₁ e (openOverlapGlueInl_eq_inr_iff e) he hIso)
    (liftedChart_isometry_pullback (openOverlapGlueInr_isOpenEmbedding e) (openOverlapGlueInl_isOpenEmbedding e)
      G₁ G₀ e.symm hRel he' hIso')

omit [DecidableEq I] in
/-- A shared local parametrization identifies the original tangent
metrics if both of their pullbacks agree in that parametrization. -/
theorem tangent_isometry_of_common_pullback {P E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P] (J : ModelWithCorners ℝ E H)
    (G₀ : Metric I M) (G₁ : Metric I N) (e : M → N) (f : P → M) (g : P → N) (p : P)
    (hf : IsLocalDiffeomorphAt J (Model I) ∞ f p)
    (he : MDifferentiableAt (Model I) (Model I) e (f p))
    (hMaps : g =ᶠ[𝓝 p] e ∘ f)
    (hPull : ∀ u w, G₁.inner (g p) ((mfderiv J (Model I) g p) u) ((mfderiv J (Model I) g p) w) =
      G₀.inner (f p) ((mfderiv J (Model I) f p) u) ((mfderiv J (Model I) f p) w)) :
    ∀ u w, G₁.inner (e (f p))
      ((mfderiv (Model I) (Model I) e (f p)) u) ((mfderiv (Model I) (Model I) e (f p)) w) =
        G₀.inner (f p) u w := by
  let L : E →L[ℝ] V (I := I) := mfderiv J (Model I) f p
  let A : E →L[ℝ] V (I := I) := mfderiv J (Model I) g p
  let B : V (I := I) →L[ℝ] V (I := I) := mfderiv (Model I) (Model I) e (f p)
  have hF : Function.Surjective L := (hf.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hA : A = B.comp L := hMaps.mfderiv_eq.trans (mfderiv_comp p he (hf.mdifferentiableAt (by simp)))
  have hMapsAt : g p = e (f p) := hMaps.self_of_nhds
  have hAgreement (u w : E) :
      G₁.inner (e (f p)) (B (L u)) (B (L w)) = G₀.inner (f p) (L u) (L w) := by
    have h := hPull u w
    change G₁.inner (g p) (A u) (A w) = _ at h
    rw [hMapsAt, hA] at h
    exact h
  intro u w
  obtain ⟨u', rfl⟩ := hF u
  obtain ⟨w', rfl⟩ := hF w
  exact hAgreement u' w'

end

end Uniruledness.AbelianCover
