import Uniruledness.AbelianCover.HalfSpaceLocalBoundaryPush

/-!
# Local smooth extension and normal velocity of inward chart motions
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d + 1)
private abbrev I (d : ℕ) := 𝓡∂ (d + 1)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (H d) M] [IsManifold (I d) ∞ M]

/-- The ordinary positive-time model used for a boundary motion. -/
def halfSpaceBoundaryMotionDomain (d : ℕ) : Set (ℝ × E d) :=
  Ici (0 : ℝ) ×ˢ range (I d)

/-- A local ordinary smooth extension of a boundary motion. Its
time-zero map is exactly the ordinary identity, including across
the model hyperplane. -/
structure HalfSpaceBoundaryMotionExtension (move : ℝ → M → M)
    (c : OpenPartialHomeomorph M (H d)) (w : E d) where
  formula : ℝ × E d → E d
  smoothNear : ∀ᶠ v in 𝓝 ((0, w) : ℝ × E d), ContDiffAt ℝ ∞ formula v
  zero_identity : ∀ v, formula (0, v) = v
  agrees : ∀ᶠ v in 𝓝[halfSpaceBoundaryMotionDomain d] ((0, w) : ℝ × E d),
    let x := c.symm ((I d).symm v.2)
    move v.1 x ∈ c.source ∧ (I d) (c (move v.1 x)) = formula v

namespace HalfSpaceBoundaryMotionExtension

variable {move : ℝ → M → M} {c : OpenPartialHomeomorph M (H d)} {w : E d}

/-- The inward velocity contributed by a local extension. -/
def normalVelocity (F : HalfSpaceBoundaryMotionExtension move c w) : ℝ :=
  (fderiv ℝ F.formula (0, w) (1, 0)) 0

end HalfSpaceBoundaryMotionExtension

private theorem tendsto_snd_motionDomain (w : E d) :
    Tendsto (Prod.snd : ℝ × E d → E d)
      (𝓝[halfSpaceBoundaryMotionDomain d] ((0, w) : ℝ × E d)) (𝓝[range (I d)] w) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨continuous_snd.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact hv.2

private theorem halfSpaceMotion_chart_point (c : OpenPartialHomeomorph M (H d)) (p : M)
    (hp : p ∈ c.source) :
    c.symm ((I d).symm ((I d) (c p))) = p := by
  rw [(I d).left_inv, c.left_inv hp]

/-- A supported chart motion that is inactive near the boundary point
has the identity as a smooth local model. -/
theorem halfSpaceLocalBoundaryPush_inactive_extension (C : HalfSpaceLocalBoundaryPushData d M)
    (c : OpenPartialHomeomorph M (H d)) (p : M) (hp : p ∈ c.source)
    (hOut : p ∉ C.supportCore) :
    ∃ F : HalfSpaceBoundaryMotionExtension C.move c ((I d) (c p)), F.normalVelocity = 0 := by
  let w := (I d) (c p)
  let x (v : E d) := c.symm ((I d).symm v)
  have hW : (I d).symm w ∈ c.target := by
    rw [(I d).left_inv]
    exact c.map_source hp
  have hx : x w = p := halfSpaceMotion_chart_point c p hp
  have hCont : ContinuousAt x w := (c.symm.continuousAt hW).comp (I d).continuous_symm.continuousAt
  have hNearX : ∀ᶠ v in 𝓝 w, x v ∉ C.supportCore :=
    hCont.eventually (C.supportCore_isCompact.isClosed.isOpen_compl.eventually_mem (hx.symm ▸ hOut))
  have hNearT : ∀ᶠ v in 𝓝 w, (I d).symm v ∈ c.target :=
    (I d).continuous_symm.continuousAt.eventually (c.open_target.eventually_mem hW)
  have ht := tendsto_snd_motionDomain w
  have hG : ∀ᶠ v in 𝓝[halfSpaceBoundaryMotionDomain d] ((0, w) : ℝ × E d),
      C.move v.1 (x v.2) ∈ c.source ∧ (I d) (c (C.move v.1 (x v.2))) = v.2 := by
    filter_upwards [ht.eventually (hNearX.filter_mono nhdsWithin_le_nhds),
      ht.eventually (hNearT.filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin] with v hvX hvT hvR
    rw [C.move_eq_self_of_not_mem_supportCore v.1 (x v.2) hvX]
    refine ⟨c.map_target hvT, ?_⟩
    change (I d) (c (c.symm ((I d).symm v.2))) = _
    rw [c.right_inv hvT, (I d).right_inv hvR.2]
  let Q : HalfSpaceBoundaryMotionExtension C.move c w :=
    ⟨Prod.snd, Filter.Eventually.of_forall (fun _ => contDiff_snd.contDiffAt), fun _ => rfl, hG⟩
  refine ⟨Q, ?_⟩
  change fderiv ℝ (Prod.snd : ℝ × E d → E d) (0, w) (1, 0) 0 = 0
  have hDer : HasFDerivAt (Prod.snd : ℝ × E d → E d) (ContinuousLinearMap.snd ℝ ℝ (E d)) (0, w) :=
    (ContinuousLinearMap.snd ℝ ℝ (E d)).hasFDerivAt
  rw [hDer.fderiv]
  rfl

set_option maxHeartbeats 31000000 in
/-- A supported chart motion in a common boundary neighborhood has
an ordinary local smooth extension, with normal velocity equal to
its bump weight times the positive normal derivative of the actual
chart transition. -/
theorem halfSpaceLocalBoundaryPush_active_extension (A : HalfSpaceBoundaryExtensionAtlas d M)
    (C : HalfSpaceLocalBoundaryPushData d M) (c : OpenPartialHomeomorph M (H d))
    (hc : c ∈ atlas (H d) M) (p : M) (hP : (I d).IsBoundaryPoint p)
    (hp : p ∈ c.source) (hC : p ∈ C.chart.source) :
    ∃ F : HalfSpaceBoundaryMotionExtension C.move c ((I d) (c p)),
      0 ≤ F.normalVelocity ∧ (0 < C.weight p → 0 < F.normalVelocity) := by
  let w := (I d) (c p)
  let v := (I d) (C.chart p)
  let S := range (I d)
  let D := halfSpaceBoundaryMotionDomain d
  have hwR : w ∈ S := mem_range_self _
  have hvR : v ∈ S := mem_range_self _
  have hBack : c.symm ((I d).symm w) = p := halfSpaceMotion_chart_point c p hp
  have hBack' : C.chart.symm ((I d).symm v) = p := halfSpaceMotion_chart_point C.chart p hC
  have hW : (I d).symm w ∈ c.target := by
    rw [(I d).left_inv]
    exact c.map_source hp
  have hV : (I d).symm v ∈ C.chart.target := by
    rw [(I d).left_inv]
    exact C.chart.map_source hC
  have hO : w ∈ halfSpaceCoordinateOverlap c C.chart :=
    ⟨⟨hW, by change c.symm ((I d).symm w) ∈ C.chart.source; rw [hBack]; exact hC⟩, hwR⟩
  have hO' : v ∈ halfSpaceCoordinateOverlap C.chart c :=
    ⟨⟨hV, by change C.chart.symm ((I d).symm v) ∈ c.source; rw [hBack']; exact hp⟩, hvR⟩
  have hw0 := (halfSpaceBoundaryPoint_iff_chart_zero c hc p hp).mp hP
  have hv0 := (halfSpaceBoundaryPoint_iff_chart_zero C.chart C.mem_atlas p hC).mp hP
  obtain ⟨g, hg, hgEq⟩ := A c C.chart hc C.mem_atlas w hO hw0
  obtain ⟨h, hh, hhEq⟩ := A C.chart c C.mem_atlas hc v hO' hv0
  have hgW : g w = v := by
    rw [← hgEq.self_of_nhdsWithin hwR]
    change (I d) (C.chart (c.symm ((I d).symm w))) = _
    rw [hBack]
  have hhV : h v = w := by
    rw [← hhEq.self_of_nhdsWithin hvR]
    change (I d) (c (C.chart.symm ((I d).symm v))) = _
    rw [hBack']
  let raw (q : ℝ × E d) := h (C.modelMove q.1 (g q.2))
  let u (q : ℝ × E d) := C.modelMove q.1 (g q.2)
  have hu0 : u (0, w) = v := by
    change C.modelMove 0 (g w) = _
    rw [C.modelMove_zero, hgW]
  have hGnear : ∀ᶠ q in 𝓝 ((0, w) : ℝ × E d), ContDiffAt ℝ ∞ g q.2 :=
    continuous_snd.continuousAt.eventually hg
  have huNear : ∀ᶠ q in 𝓝 ((0, w) : ℝ × E d), ContDiffAt ℝ ∞ u q := by
    filter_upwards [hGnear] with q hq
    have hs : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E d → E d) q := contDiff_snd.contDiffAt
    have hf : ContDiffAt ℝ ∞ (Prod.fst : ℝ × E d → ℝ) q := contDiff_fst.contDiffAt
    have hgs : ContDiffAt ℝ ∞ (fun z : ℝ × E d => g z.2) q := hq.comp q hs
    have hProd : ContDiffAt ℝ ∞ (fun z : ℝ × E d => (z.1, g z.2)) q := hf.prodMk hgs
    have hM : ContDiffAt ℝ ∞ (fun z : ℝ × E d => C.modelMove z.1 z.2) (q.1, g q.2) :=
      C.modelMove_contDiff.contDiffAt
    change ContDiffAt ℝ ∞ ((fun z : ℝ × E d => C.modelMove z.1 z.2) ∘ (fun z : ℝ × E d => (z.1, g z.2))) q
    exact hM.comp q hProd
  have huCont : ContinuousAt u (0, w) := huNear.self_of_nhds.continuousAt
  have huT : Tendsto u (𝓝 ((0, w) : ℝ × E d)) (𝓝 v) := hu0 ▸ huCont
  have hRawNear : ∀ᶠ q in 𝓝 ((0, w) : ℝ × E d), ContDiffAt ℝ ∞ raw q := by
    filter_upwards [huNear, huT.eventually hh] with q hq hq'
    exact hq'.comp q hq
  let F (q : ℝ × E d) := raw q - raw (0, q.2) + q.2
  have hFNear : ∀ᶠ q in 𝓝 ((0, w) : ℝ × E d), ContDiffAt ℝ ∞ F q := by
    have hZeroMap : Continuous (fun q : ℝ × E d => ((0 : ℝ), q.2)) :=
      continuous_const.prodMk continuous_snd
    have hRaw0 : ∀ᶠ q in 𝓝 ((0, w) : ℝ × E d), ContDiffAt ℝ ∞ raw (0, q.2) :=
      hZeroMap.continuousAt.eventually hRawNear
    filter_upwards [hRawNear, hRaw0] with q hq hq0
    exact (hq.sub (hq0.comp q (contDiff_const.prodMk contDiff_snd).contDiffAt)).add contDiff_snd.contDiffAt
  have hFZero (z : E d) : F (0, z) = z := by simp [F]
  have ht := tendsto_snd_motionDomain w
  have hNearO : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), q.2 ∈ halfSpaceCoordinateOverlap c C.chart :=
    ht.eventually (halfSpaceCoordinateOverlap_mem_nhdsWithin c C.chart w hO)
  have hNearG : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), halfSpaceCoordinateChange c C.chart q.2 = g q.2 :=
    ht.eventually hgEq
  have hGRange : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), g q.2 ∈ S := by
    filter_upwards [hNearG] with q hq
    rw [← hq]
    exact halfSpaceCoordinateChange_mem_range c C.chart q.2
  have hURange : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), u q ∈ S := by
    filter_upwards [hGRange, self_mem_nhdsWithin] with q hG hD
    exact C.modelMove_maps_halfSpace q.1 (g q.2) hD.1 hG
  have huT' : Tendsto u (𝓝[D] ((0, w) : ℝ × E d)) (𝓝[S] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨huT.mono_left nhdsWithin_le_nhds, hURange⟩
  have hNearUO : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), u q ∈ halfSpaceCoordinateOverlap C.chart c :=
    huT'.eventually (halfSpaceCoordinateOverlap_mem_nhdsWithin C.chart c v hO')
  have hNearU : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), halfSpaceCoordinateChange C.chart c (u q) = h (u q) :=
    huT'.eventually hhEq
  have hgT : Tendsto (fun q : ℝ × E d => g q.2) (𝓝[D] ((0, w) : ℝ × E d)) (𝓝[S] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hGRange⟩
    have hCont : ContinuousAt (fun q : ℝ × E d => g q.2) (0, w) :=
      hg.self_of_nhds.continuousAt.comp continuous_snd.continuousAt
    rw [← hgW]
    exact hCont.continuousWithinAt
  have hhNearBase : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), halfSpaceCoordinateChange C.chart c (g q.2) = h (g q.2) :=
    hgT.eventually hhEq
  have hRawZero : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d), raw (0, q.2) = q.2 := by
    filter_upwards [hhNearBase, hNearG, hNearO] with q hH hG hOq
    change h (C.modelMove 0 (g q.2)) = q.2
    rw [C.modelMove_zero, ← hH, ← hG]
    change (I d) (c (C.chart.symm ((I d).symm (halfSpaceCoordinateChange c C.chart q.2)))) = q.2
    rw [halfSpaceCoordinateChange_back c C.chart q.2 hOq,
      c.right_inv hOq.1.1, (I d).right_inv hOq.2]
  have hAgrees : ∀ᶠ q in 𝓝[D] ((0, w) : ℝ × E d),
      let x := c.symm ((I d).symm q.2)
      C.move q.1 x ∈ c.source ∧ (I d) (c (C.move q.1 x)) = F q := by
    filter_upwards [hNearO, hNearG, hNearUO, hNearU, hRawZero] with q hOq hGq hOuq hUq hZq
    let x := c.symm ((I d).symm q.2)
    have hxC : x ∈ C.chart.source := hOq.1.2
    have hGval : g q.2 = (C.chart.extend (I d)) x := hGq.symm
    have hUval : u q = C.modelMove q.1 (C.chart.extend (I d) x) := congrArg (C.modelMove q.1) hGval
    have hTarget : C.modelMove q.1 (C.chart.extend (I d) x) ∈ (C.chart.extend (I d)).target := by
      rw [← hUval, C.chart.extend_target]
      exact ⟨hOuq.1.1, hOuq.2⟩
    have hMove := C.move_apply q.1 x hxC hTarget
    change C.move q.1 x ∈ c.source ∧ (I d) (c (C.move q.1 x)) = F q
    rw [hMove, ← hUval]
    refine ⟨hOuq.1.2, ?_⟩
    change halfSpaceCoordinateChange C.chart c (u q) = _
    rw [hUq]
    change raw q = raw q - raw (0, q.2) + q.2
    rw [hZq, sub_add_cancel]
  let R : HalfSpaceBoundaryMotionExtension C.move c w := ⟨F, hFNear, hFZero, hAgrees⟩
  have hVelocity : R.normalVelocity = C.weight p *
      (fderiv ℝ h v (realHalfSpaceConsLinearEquiv d (1, 0))) 0 := by
    let dir := realHalfSpaceConsLinearEquiv d (1, 0)
    let a := C.bump v
    let K : ℝ →L[ℝ] E d := (ContinuousLinearMap.id ℝ ℝ).smulRight (a • dir)
    have hInner : HasFDerivAt (fun t : ℝ => C.modelMove t v) K 0 := by
      have hEq : (fun t : ℝ => C.modelMove t v) = fun t => K t + v := by
        funext t
        change v + (t * a) • dir = t • (a • dir) + v
        rw [smul_smul]
        exact add_comm _ _
      rw [hEq]
      exact HasFDerivAt.add_const v K.hasFDerivAt
    have hRay : HasFDerivAt (fun t : ℝ => F (t, w)) ((fderiv ℝ h v).comp K) 0 := by
      have hhDer : HasFDerivAt h (fderiv ℝ h v) v :=
        (hh.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hhDer' : HasFDerivAt h (fderiv ℝ h v) (C.modelMove 0 v) := by
        rw [C.modelMove_zero]
        exact hhDer
      have hDer' : HasFDerivAt (fun t : ℝ => h (C.modelMove t v)) ((fderiv ℝ h v).comp K) 0 :=
        hhDer'.comp 0 hInner
      have hAff : (fun t : ℝ => F (t, w)) =
          fun t => h (C.modelMove t v) - raw (0, w) + w := by
        funext t
        change h (C.modelMove t (g w)) - raw (0, w) + w = _
        rw [hgW]
      rw [hAff]
      exact HasFDerivAt.add_const w (HasFDerivAt.sub_const (raw (0, w)) hDer')
    let incl : ℝ →L[ℝ] ℝ × E d := ContinuousLinearMap.inl ℝ ℝ (E d)
    have hInc : HasFDerivAt (fun t : ℝ => (t, w)) incl 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const (c := w) 0)
    have hRay' := ((hFNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ) hInc)
    have hDerEq := hRay'.unique hRay
    have hAt := DFunLike.congr_fun hDerEq (1 : ℝ)
    change fderiv ℝ F (0, w) (1, 0) = (fderiv ℝ h v) (K 1) at hAt
    change (fderiv ℝ F (0, w) (1, 0)) 0 = _
    rw [hAt, show K 1 = a • dir from by simp [K], map_smul, C.weight_of_mem_source p hC]
    rfl
  have hVeq : realHalfSpaceConsLinearEquiv d (0, (realHalfSpaceConsLinearEquiv d).symm v |>.2) = v := by
    have hv' : ((realHalfSpaceConsLinearEquiv d).symm v).1 = 0 := by rw [realHalfSpaceConsLinearEquiv_symm_first]; exact hv0
    rw [← hv']
    exact (realHalfSpaceConsLinearEquiv d).apply_symm_apply v
  have hhPos : 0 < (fderiv ℝ h v (realHalfSpaceConsLinearEquiv d (1, 0))) 0 := by
    let z := ((realHalfSpaceConsLinearEquiv d).symm v).2
    have hPos := halfSpaceBoundaryExtension_normal_derivative_pos C.chart c C.mem_atlas hc z
      (show realHalfSpaceConsLinearEquiv d (0,z) ∈ halfSpaceCoordinateOverlap C.chart c from by rw [hVeq]; exact hO')
      h (by rw [hVeq]; exact hh) (by rw [hVeq]; exact hhEq)
    rw [hVeq] at hPos
    exact hPos
  exact ⟨R, hVelocity.symm ▸ mul_nonneg (C.weight_nonneg p) hhPos.le,
    fun hP => hVelocity.symm ▸ mul_pos hP hhPos⟩

end

end Uniruledness.AbelianCover
