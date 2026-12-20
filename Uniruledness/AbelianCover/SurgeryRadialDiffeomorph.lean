import Uniruledness.AbelianCover.SurgeryRadiusReparametrization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Extend the surgery collar's radial change to the entire normal disk. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Classical in
/-- Change the norm of a nonzero vector by a scalar function, fixing its
direction and the origin. -/
def radialNormMap (φ : ℝ → ℝ) (x : V) : V :=
  if x = 0 then 0 else (φ ‖x‖ / ‖x‖) • x

private theorem radialNormMap_norm (φ : ℝ → ℝ) (hφ : ∀ s > 0, 0 < φ s) {x : V} (hx : x ≠ 0) :
    ‖radialNormMap φ x‖ = φ ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialNormMap, ite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hφ _ hr) hr),
    div_mul_cancel₀ _ hr.ne']

private theorem radialNormMap_comp_cancel (φ ψ : ℝ → ℝ) (hφ : ∀ s > 0, 0 < φ s)
    (hCancel : ∀ s > 0, ψ (φ s) = s) (x : V) :
    radialNormMap ψ (radialNormMap φ x) = x := by
  by_cases hx : x = 0
  · subst x
    simp [radialNormMap]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hn := radialNormMap_norm φ hφ hx
    have hl : radialNormMap φ x ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hφ _ hr)
    rw [radialNormMap, ite_eq_right hl, hn, hCancel _ hr,
      radialNormMap, ite_eq_right hx, smul_smul]
    rw [show ‖x‖ / φ ‖x‖ * (φ ‖x‖ / ‖x‖) = 1 from by field_simp [(hφ _ hr).ne', hr.ne'], one_smul]

private theorem radialNormMap_contDiff (φ : ℝ → ℝ) (k : ℝ)
    (hφ : ∀ s > 0, ContDiffAt ℝ ∞ φ s)
    {δ : ℝ} (hδ : 0 < δ) (hLinear : ∀ s ∈ Ioo 0 δ, φ s = k * s) :
    ContDiff ℝ ∞ (radialNormMap (V := V) φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_id.const_smul k).congr_of_eventuallyEq
    have hCont : ContinuousAt (norm : V → ℝ) (0 : V) := continuous_norm.continuousAt
    have hNear : ∀ᶠ y : V in 𝓝 0, ‖y‖ < δ :=
      hCont.eventually (isOpen_Iio.eventually_mem
        (show ‖(0 : V)‖ ∈ Iio δ from by simp only [norm_zero, mem_Iio]; exact hδ))
    filter_upwards [hNear] with y hy
    by_cases h0 : y = 0
    · simp [h0, radialNormMap]
    · have hp : 0 < ‖y‖ := norm_pos_iff.mpr h0
      rw [radialNormMap, ite_eq_right h0, hLinear _ ⟨hp, hy⟩, mul_div_cancel_right₀ _ hp.ne']
      rfl
  · have hn : ContDiffAt ℝ ∞ (norm : V → ℝ) x := contDiffAt_norm ℝ hx
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hSm := (((hφ _ hp).comp x hn).div hn hp.ne').smul contDiffAt_id
    apply hSm.congr_of_eventuallyEq
    exact (isOpen_compl_singleton.eventually_mem (show x ∈ ({0}ᶜ : Set V) from hx)).mono fun y hy =>
      ite_eq_right hy

/-- The logarithmic surgery radius extends to a smooth radial
diffeomorphism at the disk center, where it is a linear dilation. -/
theorem exists_surgeryRadialDiffeomorph {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∃ (κ : ℝ) (r : ℝ → ℝ) (F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V), 0 < κ ∧
      ContDiff ℝ ∞ r ∧ StrictMono r ∧ range r = Ioi 0 ∧
      (∀ s ≤ ε, r s = κ * Real.exp s) ∧ (∀ s ≥ 2 * ε, r s = s) ∧
      F 0 = 0 ∧
      (∀ x, x ≠ 0 → F x = (r (Real.log ‖x‖ + d) / ‖x‖) • x) ∧
      ∀ (s : ℝ) (v : V), ‖v‖ = 1 → F (Real.exp s • v) = r (s + d) • v := by
  obtain ⟨κ, r, S, hκ, hr, hRStrict, hrPos, hInner, hOuter, hInv, hSR, hInvInner⟩ :=
    exists_surgeryRadiusReparametrization_with_inverse hε
  let φ (t : ℝ) := r (Real.log t + d)
  let ψ (t : ℝ) := Real.exp (S t - d)
  have hφ (t : ℝ) (_ : 0 < t) : 0 < φ t := hrPos _
  have hψ (t : ℝ) (_ : 0 < t) : 0 < ψ t := Real.exp_pos _
  have hφSm (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ φ t :=
    hr.contDiffAt.comp t ((Real.contDiffAt_log.mpr ht.ne').add contDiffAt_const)
  have hψSm (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ ψ t :=
    Real.contDiff_exp.contDiffAt.comp t ((hInv t ht).1.sub contDiffAt_const)
  have hφLin (t : ℝ) (ht : t ∈ Ioo 0 (Real.exp (ε - d))) : φ t = (κ * Real.exp d) * t := by
    have h : Real.log t + d ≤ ε := by
      have h := (Real.log_lt_iff_lt_exp ht.1).mpr ht.2
      linarith
    change r (Real.log t + d) = _
    rw [hInner _ h, Real.exp_add, Real.exp_log ht.1]
    ring
  have hψLin (t : ℝ) (ht : t ∈ Ioo 0 (κ * Real.exp ε)) : ψ t = (κ⁻¹ * Real.exp (-d)) * t := by
    change Real.exp (S t - d) = _
    rw [hInvInner t ht.1 ht.2.le, sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos ht.1 hκ)]
    rw [div_eq_mul_inv]
    ring
  have hψφ (t : ℝ) (ht : 0 < t) : ψ (φ t) = t := by
    change Real.exp (S (r (Real.log t + d)) - d) = _
    rw [hSR, add_sub_cancel_right, Real.exp_log ht]
  have hφψ (t : ℝ) (ht : 0 < t) : φ (ψ t) = t := by
    change r (Real.log (Real.exp (S t - d)) + d) = _
    rw [Real.log_exp, sub_add_cancel, (hInv t ht).2]
  let F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
    { toFun := radialNormMap φ
      invFun := radialNormMap ψ
      left_inv := radialNormMap_comp_cancel φ ψ hφ hψφ
      right_inv := radialNormMap_comp_cancel ψ φ hψ hφψ
      contMDiff_toFun := (radialNormMap_contDiff φ (κ * Real.exp d) hφSm (Real.exp_pos _) hφLin).contMDiff
      contMDiff_invFun :=
        (radialNormMap_contDiff ψ (κ⁻¹ * Real.exp (-d)) hψSm (mul_pos hκ (Real.exp_pos _)) hψLin).contMDiff }
  have hrng : range r = Ioi 0 := by
    ext t
    exact ⟨fun ⟨s, hs⟩ => hs ▸ hrPos s, fun ht => ⟨S t, (hInv t ht).2⟩⟩
  refine ⟨κ, r, F, hκ, hr, hRStrict, hrng, hInner, hOuter, ?_, ?_, ?_⟩
  · change radialNormMap φ (0 : V) = 0
    simp [radialNormMap]
  · intro x hx
    exact ite_eq_right hx
  · intro s v hv
    have hn : ‖Real.exp s • v‖ = Real.exp s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hv, mul_one]
    have hx : Real.exp s • v ≠ 0 := norm_pos_iff.mp (hn.symm ▸ Real.exp_pos s)
    change radialNormMap φ (Real.exp s • v) = _
    rw [radialNormMap, ite_eq_right hx, hn]
    change (r (Real.log (Real.exp s) + d) / Real.exp s) • (Real.exp s • v) = _
    rw [Real.log_exp, smul_smul, div_mul_cancel₀ _ (Real.exp_pos _).ne']

set_option maxHeartbeats 7500000 in
/-- A radial ambient diffeomorphism contracts the entire inner disk
by a specified positive factor and is the identity outside a larger
disk. The same profile works in every normal dimension. -/
theorem exists_supported_radial_contraction {b R κ : ℝ}
    (hb : 0 < b) (hbR : b < R) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ (φ : ℝ → ℝ) (F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V),
      StrictMono φ ∧ φ 0 = 0 ∧
      (∀ s ≤ b, φ s = κ * s) ∧ (∀ s ≥ R, φ s = s) ∧
      F 0 = 0 ∧
      (∀ (s : ℝ) (v : V), 0 < s → ‖v‖ = 1 → F (s • v) = φ s • v) ∧
      (∀ v : V, ‖v‖ ≤ b → F v = κ • v) ∧
      ∀ v : V, R ≤ ‖v‖ → F v = v := by
  classical
  let τ (s : ℝ) := Real.smoothTransition ((s - b) / (R - b))
  let m (s : ℝ) := κ + (1 - κ) * τ s
  let φ (s : ℝ) := m s * s
  have hδ := sub_pos.mpr hbR
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hτM : Monotone τ := Real.smoothTransition.monotone.comp fun x y hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hδ.le
  have hm : ContDiff ℝ ∞ m := contDiff_const.add (contDiff_const.mul hτ)
  have hmM : Monotone m := fun x y hxy =>
    add_le_add (le_refl κ) (mul_le_mul_of_nonneg_left (hτM hxy) (sub_nonneg.mpr hκ₁))
  have hmPos (x : ℝ) : 0 < m x := add_pos_of_pos_of_nonneg hκ
    (mul_nonneg (sub_nonneg.mpr hκ₁) (Real.smoothTransition.nonneg _))
  have hφ : ContDiff ℝ ∞ φ := hm.mul contDiff_id
  have hInner (s : ℝ) (hs : s ≤ b) : φ s = κ * s := by
    have ht : τ s = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hδ.le)
    simp [φ, m, ht]
  have hOuter (s : ℝ) (hs : R ≤ s) : φ s = s := by
    have ht : τ s = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδ).mpr (by linarith))
    dsimp [φ, m]
    rw [ht]
    ring
  have hPos (s : ℝ) : 0 < deriv φ s := by
    by_cases hs : s < b
    · have he : φ =ᶠ[𝓝 s] fun x => κ * x :=
        (isOpen_Iio.eventually_mem hs).mono fun x hx => hInner x hx.le
      have hd : HasDerivAt (fun x : ℝ => κ * x) κ s := by
        simpa using (hasDerivAt_id s).const_mul κ
      rw [he.deriv_eq, hd.deriv]
      exact hκ
    · have hd := (hm.differentiable (by simp) s).hasDerivAt.mul (hasDerivAt_id s)
      change HasDerivAt φ _ s at hd
      rw [hd.deriv]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg hmM.deriv_nonneg (hb.le.trans (le_of_not_gt hs))) (by simpa using hmPos s)
  have hStrict : StrictMono φ := strictMono_of_deriv_pos hPos
  have hSurj : Function.Surjective φ := by
    intro y
    let l := min b (y / κ)
    let u := max R y
    have hlu : l ≤ u := (min_le_left _ _).trans (hbR.le.trans (le_max_left _ _))
    have hL : φ l ≤ y := by
      rw [hInner _ (min_le_left _ _)]
      calc
        κ * l ≤ κ * (y / κ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
        _ = y := by field_simp
    have hU : y ≤ φ u := by rw [hOuter _ (le_max_left _ _)]; exact le_max_right _ _
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hlu hφ.continuous.continuousOn ⟨hL, hU⟩
    exact ⟨s, hs⟩
  let ψ : ℝ → ℝ := fun t => Classical.choose (hSurj t)
  have hφψ (s : ℝ) : φ (ψ s) = s := Classical.choose_spec (hSurj s)
  have hψφ (s : ℝ) : ψ (φ s) = s := hStrict.injective (hφψ (φ s))
  have hZero : φ 0 = 0 := by simp [φ]
  have hφPos (s : ℝ) (hs : 0 < s) : 0 < φ s := hZero ▸ hStrict hs
  have hψPos (s : ℝ) (hs : 0 < s) : 0 < ψ s := by
    apply hStrict.lt_iff_lt.mp
    rw [hZero, hφψ]
    exact hs
  have hψSmooth (t : ℝ) : ContDiffAt ℝ ∞ ψ t := by
    let x := ψ t
    let c := deriv φ x
    have hc : c ≠ 0 := (hPos x).ne'
    let L : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ c hc
        continuous_toFun := continuous_id.const_smul c
        continuous_invFun := continuous_id.const_smul c⁻¹ }
    have hd : HasFDerivAt φ (L : ℝ →L[ℝ] ℝ) x := by
      convert ((hφ.differentiable (by simp) x).hasDerivAt.hasFDerivAt) using 1
      apply ContinuousLinearMap.ext
      intro z
      change c * z = z * c
      exact mul_comm c z
    have hs := (hφ.contDiffAt (x := x)).to_localInverse hd (by simp : ∞ ≠ 0)
    let U := (hφ.contDiffAt (x := x)).toOpenPartialHomeomorph φ hd (by simp : ∞ ≠ 0)
    have hAt : φ x = t := hφψ t
    have htU : t ∈ U.target := hAt ▸ U.map_source
      ((hφ.contDiffAt (x := x)).mem_toOpenPartialHomeomorph_source hd (by simp : ∞ ≠ 0))
    have hs' : ContDiffAt ℝ ∞ U.symm t := hAt ▸ hs
    apply hs'.congr_of_eventuallyEq
    filter_upwards [U.open_target.eventually_mem htU] with y hy
    exact hStrict.injective ((hφψ y).trans (U.right_inv hy).symm)
  have hψLin (s : ℝ) (hs : s ∈ Ioo 0 (κ * b)) : ψ s = κ⁻¹ * s := by
    apply hStrict.injective
    rw [hφψ, hInner _ ((inv_mul_le_iff₀ hκ).mpr hs.2.le)]
    rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  let F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
    { toFun := radialNormMap φ
      invFun := radialNormMap ψ
      left_inv := radialNormMap_comp_cancel φ ψ hφPos (fun s _ => hψφ s)
      right_inv := radialNormMap_comp_cancel ψ φ hψPos (fun s _ => hφψ s)
      contMDiff_toFun := (radialNormMap_contDiff φ κ (fun _ _ => hφ.contDiffAt)
        hb (fun s hs => hInner s hs.2.le)).contMDiff
      contMDiff_invFun := (radialNormMap_contDiff ψ κ⁻¹ (fun s _ => hψSmooth s)
        (mul_pos hκ hb) hψLin).contMDiff }
  have hF (v : V) (hv : v ≠ 0) : F v = (φ ‖v‖ / ‖v‖) • v := ite_eq_right hv
  have hF₀ : F 0 = 0 := by change radialNormMap φ _ = _; simp [radialNormMap]
  refine ⟨φ, F, hStrict, hZero, hInner, hOuter, hF₀, ?_, ?_, ?_⟩
  · intro s v hs hv
    have hn : ‖s • v‖ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hv, mul_one]
    rw [hF _ (norm_pos_iff.mp (hn.symm ▸ hs)), hn, smul_smul, div_mul_cancel₀ _ hs.ne']
  · intro v hv
    by_cases hz : v = 0
    · simp [hz, hF₀]
    · rw [hF _ hz, hInner _ hv, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  · intro v hv
    have hn := (hb.trans hbR).trans_le hv
    rw [hF _ (norm_pos_iff.mp hn), hOuter _ hv, div_self hn.ne', one_smul]

/-- A positive radial map has the specified norm in every nonzero direction. -/
theorem radialMap_norm_of_ray (F : V → V) (φ : ℝ → ℝ)
    (hφ : ∀ s > 0, 0 < φ s)
    (hF : ∀ (s : ℝ) (v : V), 0 < s → ‖v‖ = 1 → F (s • v) = φ s • v)
    (v : V) (hv : v ≠ 0) : ‖F v‖ = φ ‖v‖ := by
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hUnit : ‖u‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have hRestore : ‖v‖ • u = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  have hRay := hF ‖v‖ u h hUnit
  rw [hRestore] at hRay
  rw [hRay, norm_smul, Real.norm_eq_abs, abs_of_pos (hφ _ h), hUnit, mul_one]

/-- A radial diffeomorphism carries each closed disk onto the closed
disk with the corresponding radius. -/
theorem radialDiffeomorph_image_closedBall (F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (φ : ℝ → ℝ)
    (hφ : ∀ s > 0, 0 < φ s) (hMono : StrictMonoOn φ (Ioi 0)) (hF₀ : F 0 = 0)
    (hF : ∀ (s : ℝ) (v : V), 0 < s → ‖v‖ = 1 → F (s • v) = φ s • v)
    {a : ℝ} (ha : 0 < a) : F '' closedBall 0 a = closedBall 0 (φ a) := by
  have hNorm (v : V) : ‖F v‖ ≤ φ a ↔ ‖v‖ ≤ a := by
    by_cases hv : v = 0
    · simp [hv, hF₀, ha.le, (hφ a ha).le]
    · rw [radialMap_norm_of_ray F φ hφ hF v hv]
      exact hMono.le_iff_le (show ‖v‖ ∈ Ioi (0 : ℝ) from norm_pos_iff.mpr hv) ha
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((hNorm v).mpr (mem_closedBall_zero_iff.mp hv))
  · intro hw
    refine ⟨F.symm w, mem_closedBall_zero_iff.mpr ((hNorm _).mp ?_), F.right_inv w⟩
    rw [F.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp hw

/-- A radial diffeomorphism carries each open disk onto the open disk
with the corresponding radius. -/
theorem radialDiffeomorph_image_ball (F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (φ : ℝ → ℝ)
    (hφ : ∀ s > 0, 0 < φ s) (hMono : StrictMonoOn φ (Ioi 0)) (hF₀ : F 0 = 0)
    (hF : ∀ (s : ℝ) (v : V), 0 < s → ‖v‖ = 1 → F (s • v) = φ s • v)
    {a : ℝ} (ha : 0 < a) : F '' ball 0 a = ball 0 (φ a) := by
  have hNorm (v : V) : ‖F v‖ < φ a ↔ ‖v‖ < a := by
    by_cases hv : v = 0
    · simp [hv, hF₀, ha, hφ a ha]
    · rw [radialMap_norm_of_ray F φ hφ hF v hv]
      exact hMono.lt_iff_lt (show ‖v‖ ∈ Ioi (0 : ℝ) from norm_pos_iff.mpr hv) ha
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_ball_zero_iff.mpr ((hNorm v).mpr (mem_ball_zero_iff.mp hv))
  · intro hw
    refine ⟨F.symm w, mem_ball_zero_iff.mpr ((hNorm _).mp ?_), F.right_inv w⟩
    rw [F.apply_symm_apply]
    exact mem_ball_zero_iff.mp hw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 5000000 in
/-- A smooth scalar radial profile realized by a disk diffeomorphism on
one inner-product space gives the same disk diffeomorphism on another
inner-product space. In particular, both factors of a surgery annulus
can use the same change of radius through their respective centers. -/
theorem exists_radialDiffeomorph_partner
    (F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (q : sphere (0 : V) 1)
    (φ : ℝ → ℝ) (hF₀ : F 0 = 0)
    (hF : ∀ s > 0, F (s • (q : V)) = φ s • (q : V))
    (hφ : ∀ s > 0, 0 < φ s) (hφSm : ∀ s > 0, ContDiffAt ℝ ∞ φ s)
    (hMono : StrictMonoOn φ (Ioi 0)) (hSurj : SurjOn φ (Ioi 0) (Ioi 0))
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hLinear : ∀ s ∈ Ioo 0 δ, φ s = κ * s) :
    ∃ G : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, G 0 = 0 ∧
      ∀ (s : ℝ) (p : sphere (0 : E) 1), 0 < s → G (s • (p : E)) = φ s • (p : E) := by
  let ψ (s : ℝ) := ‖F.symm (s • (q : V))‖
  have hq : ‖(q : V)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hNorm (s : ℝ) (hs : 0 ≤ s) : ‖s • (q : V)‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hq, mul_one]
  have hψNZ (s : ℝ) (hs : 0 < s) : F.symm (s • (q : V)) ≠ 0 := by
    intro h
    have h0 : s • (q : V) = 0 := (F.right_inv _).symm.trans ((congrArg F h).trans hF₀)
    exact hs.ne' ((hNorm s hs.le).symm.trans (by rw [h0, norm_zero]))
  have hψ (s : ℝ) (hs : 0 < s) : 0 < ψ s := norm_pos_iff.mpr (hψNZ s hs)
  have hψSm (s : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ ψ s := by
    have h := contMDiffAt_iff_contDiffAt.mp (F.symm.contMDiff (s • (q : V)))
    exact (contDiffAt_norm ℝ (hψNZ s hs)).comp s (h.comp s (contDiffAt_id.smul contDiffAt_const))
  have hψφ (s : ℝ) (hs : 0 < s) : ψ (φ s) = s := by
    change ‖F.symm (φ s • (q : V))‖ = s
    rw [← hF s hs]
    exact (congrArg norm (F.left_inv _)).trans (hNorm s hs.le)
  have hφψ (s : ℝ) (hs : 0 < s) : φ (ψ s) = s := by
    obtain ⟨t, ht, h⟩ := hSurj hs
    rw [← h, hψφ t ht]
  have hψLin (s : ℝ) (hs : s ∈ Ioo 0 (φ (δ / 2))) :
      ψ s = κ⁻¹ * s := by
    have hlt : ψ s < δ / 2 :=
      (hMono.lt_iff_lt (hψ s hs.1) (half_pos hδ)).mp ((hφψ s hs.1).trans_lt hs.2)
    have h := hLinear (ψ s) ⟨hψ s hs.1, hlt.trans (half_lt_self hδ)⟩
    rw [hφψ s hs.1] at h
    calc
      ψ s = κ⁻¹ * (κ * ψ s) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      _ = κ⁻¹ * s := congrArg (κ⁻¹ * ·) h.symm
  let G : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := radialNormMap φ
      invFun := radialNormMap ψ
      left_inv := radialNormMap_comp_cancel φ ψ hφ hψφ
      right_inv := radialNormMap_comp_cancel ψ φ hψ hφψ
      contMDiff_toFun := (radialNormMap_contDiff φ κ hφSm hδ hLinear).contMDiff
      contMDiff_invFun := (radialNormMap_contDiff ψ κ⁻¹ hψSm (hφ _ (half_pos hδ)) hψLin).contMDiff }
  refine ⟨G, ?_, ?_⟩
  · change radialNormMap φ (0 : E) = 0
    simp [radialNormMap]
  · intro s p hs
    have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hn : ‖s • (p : E)‖ = s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hp, mul_one]
    have hNZ : s • (p : E) ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ hs.ne')
    change radialNormMap φ (s • (p : E)) = _
    rw [radialNormMap, ite_eq_right hNZ, hn, smul_smul, div_mul_cancel₀ _ hs.ne']

end

end Uniruledness.AbelianCover
