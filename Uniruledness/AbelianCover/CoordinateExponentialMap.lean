import Uniruledness.AbelianCover.CoordinateGeodesicInitialData
import Uniruledness.AbelianCover.ODEEquilibriumDerivative

/-! The differential of the coordinate exponential map at the zero section. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V (I : Type*) := I → ℝ

/-- The linearization of the position-velocity system along a constant geodesic. -/
def coordinateGeodesicZeroVelocityLinearization : (V I × V I) →L[ℝ] (V I × V I) :=
  (ContinuousLinearMap.snd ℝ (V I) (V I)).prod 0

omit [Fintype I] [DecidableEq I] in
@[simp] theorem coordinateGeodesicZeroVelocityLinearization_apply (v : V I × V I) :
    coordinateGeodesicZeroVelocityLinearization v = (v.2, 0) := rfl

/-- A geodesic starting with zero velocity is stationary. -/
@[simp] theorem coordinateGeodesicVectorField_zero_velocity (g : V I → Matrix I I ℝ) (x : V I) :
    coordinateGeodesicVectorField g (x, 0) = 0 := by
  simp [coordinateGeodesicVectorField]

set_option maxHeartbeats 1100000 in
/-- At zero velocity the acceleration is second order in the perturbation.
Only the velocity-to-position block of the differential survives. -/
theorem coordinateGeodesicVectorField_hasFDerivAt_zero_velocity (g : V I → Matrix I I ℝ)
    (x : V I) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) :
    HasFDerivAt (coordinateGeodesicVectorField g)
      coordinateGeodesicZeroVelocityLinearization (x, 0) := by
  let z₀ : V I × V I := (x, 0)
  let C (p : V I × V I) := coordinateConnectionMatrix (coordinateChristoffel g p.1) p.2
  have hV (i : I) : ContDiffAt ℝ 1 (fun p : V I × V I => p.2 i) z₀ :=
    (contDiff_apply ℝ (fun _ : I => ℝ) i).contDiffAt.comp z₀ contDiffAt_snd
  have hC (i j : I) : ContDiffAt ℝ 1 (fun p => C p i j) z₀ := by
    apply ContDiffAt.sum
    intro k _
    have hFst : ContDiffAt ℝ 1 (Prod.fst : V I × V I → V I) z₀ := contDiffAt_fst
    have hΓ := (coordinateChristoffel_contDiffAt hg hDet i k j).comp z₀ hFst
    simpa only [Function.comp_def] using (hV k).mul hΓ
  have hC₀ (i j : I) : C z₀ i j = 0 := by
    simp [C, z₀, coordinateConnectionMatrix]
  have hTerm (i j : I) : HasFDerivAt (fun p : V I × V I => C p i j * p.2 j)
      (0 : (V I × V I) →L[ℝ] ℝ) z₀ := by
    change HasFDerivAt ((fun p => C p i j) * (fun p => p.2 j)) 0 z₀
    simpa only [hC₀, show z₀.2 j = 0 from rfl, zero_smul, add_zero] using
      ((hC i j).differentiableAt one_ne_zero).hasFDerivAt.mul
        ((hV j).differentiableAt one_ne_zero).hasFDerivAt
  have hAccel : HasFDerivAt (fun p => -(C p *ᵥ p.2)) (0 : (V I × V I) →L[ℝ] V I) z₀ := by
    apply hasFDerivAt_pi''
    intro i
    have hs := (HasFDerivAt.sum (u := Finset.univ) (fun j _ => hTerm i j)).neg
    have hFun : (-(∑ j : I, fun p : V I × V I => C p i j * p.2 j)) =
        (fun p : V I × V I => (-(C p *ᵥ p.2)) i) := by
      funext p
      simp only [Pi.neg_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
    simpa only [hFun, Finset.sum_const_zero, neg_zero, ContinuousLinearMap.comp_zero] using hs
  exact hasFDerivAt_snd.prodMk hAccel

/-- Endpoints can be realized by geodesics staying in an arbitrarily small
phase-space neighborhood of each stationary geodesic nearby. -/
def coordinateGeodesicEndpointsStayNear (g : V I → Matrix I I ℝ)
    (X : V I × V I → V I) (x : V I) (τ : ℝ) : Prop :=
  ∀ W ∈ 𝓝 (x, (0 : V I)), ∀ᶠ z in 𝓝 (x, (0 : V I)), ∃ α : ℝ → V I × V I,
    α 0 = z ∧ (α τ).1 = X z ∧
    ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt α (coordinateGeodesicVectorField g (α t)) t ∧ α t ∈ W

set_option maxHeartbeats 2000000 in
/-- The short-time position map is smooth near a constant geodesic. Its
differential in the initial data sends `(δx, δv)` to `δx + τ • δv`. -/
theorem exists_coordinateGeodesic_endpoint_at_zero_velocity_with_trajectory_control
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∃ (τ : ℝ), 0 < τ ∧ ∃ X : V I × V I → V I,
      (∀ᶠ p in 𝓝 (x, 0), ContDiffAt ℝ ∞ X p) ∧
      (∀ᶠ y in 𝓝 x, X (y, 0) = y) ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (V I) (V I) +
        τ • ContinuousLinearMap.snd ℝ (V I) (V I)) (x, 0) ∧
      ∀ᶠ y in 𝓝 x, coordinateGeodesicEndpointsStayNear g X y τ := by
  let z₀ : V I × V I := (x, 0)
  let G := coordinateGeodesicVectorField g
  let D : (V I × V I) →L[ℝ] (V I × V I) := coordinateGeodesicZeroVelocityLinearization
  obtain ⟨F, hF, hAgree⟩ := exists_smooth_vectorField_eventuallyEq G z₀
    (coordinateGeodesicVectorField_eventually_contDiffAt g hU x 0 hx hDet hg)
  have hF₀ : F z₀ = 0 := hAgree.self_of_nhds.trans (coordinateGeodesicVectorField_zero_velocity g x)
  have hD : HasFDerivAt F D z₀ :=
    (coordinateGeodesicVectorField_hasFDerivAt_zero_velocity g x hDet fun i j =>
      ((hg i j x hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).congr_of_eventuallyEq hAgree
  have hNil (v : V I × V I) : D (D v) = 0 := by simp [D]
  obtain ⟨r, hr, hrD⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num) (2 * ‖D‖)
  have hab : -r ≤ r := by linarith
  let t₀ : Icc (-r) r := ⟨0, ⟨by linarith, hr.le⟩⟩
  have hSmall : (r - -r) * ‖D‖ < 1 := by
    convert hrD using 1
    ring
  obtain ⟨γ, hγ, hBase, hDer, hEq⟩ := exists_equilibrium_ode_curve_family hab t₀ F hF z₀ D
    hF₀ hD hNil hSmall
  let q := projIcc (-r) r hab
  let α (z : V I × V I) (t : ℝ) := γ z (q t)
  have hInit : ∀ᶠ z in 𝓝 z₀, α z 0 = z ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt (α z) (F (α z t)) t := by
    filter_upwards [hEq] with z hz
    have h := curveIntegral_solution_eval_initial_hasDerivAt hab t₀ F hF.continuous z (γ z) hz
    refine ⟨?_, h.2⟩
    change γ z (projIcc (-r) r hab 0) = z
    rw [show projIcc (-r) r hab 0 = t₀ from projIcc_of_mem hab t₀.2]
    exact h.1
  let eval : (V I × V I) × ℝ → V I × V I := fun p => α p.1 p.2
  have hFst : ContinuousAt (Prod.fst : (V I × V I) × ℝ → V I × V I) (z₀, 0) := continuousAt_fst
  have hSnd : ContinuousAt (Prod.snd : (V I × V I) × ℝ → ℝ) (z₀, 0) := continuousAt_snd
  have hQ : Continuous q := continuous_projIcc
  have hLeft := hγ.self_of_nhds.continuousAt.comp (f := Prod.fst) hFst
  have hRight := hQ.continuousAt.comp (f := Prod.snd) hSnd
  have hEval : ContinuousAt eval (z₀, 0) := continuous_eval.continuousAt.comp (hLeft.prodMk hRight)
  have hEval₀ : α z₀ 0 = z₀ := hInit.self_of_nhds.1
  have hNear : ∀ᶠ p in 𝓝 z₀ ×ˢ 𝓝 (0 : ℝ), F (α p.1 p.2) = G (α p.1 p.2) := by
    rw [← nhds_prod_eq]
    have hT : Tendsto eval (𝓝 (z₀, 0)) (𝓝 z₀) := by
      simpa only [show eval (z₀, 0) = z₀ from hEval₀] using hEval.tendsto
    exact hT.eventually hAgree
  obtain ⟨P, hP, T, hT, hPT⟩ := eventually_prod_iff.mp hNear
  obtain ⟨δ, hδ, hTime⟩ := Metric.eventually_nhds_iff.mp hT
  let τ := min r δ / 2
  have hτ : 0 < τ := half_pos (lt_min hr hδ)
  have hτr : τ < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have hτδ : τ < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  let tτ : Icc (-r) r := ⟨τ, ⟨by linarith, hτr.le⟩⟩
  let L : C(Icc (-r) r, V I × V I) →L[ℝ] V I :=
    (ContinuousLinearMap.fst ℝ (V I) (V I)).comp (ContinuousMap.evalCLM ℝ tτ)
  let X : V I × V I → V I := fun z => L (γ z)
  have hValue (z : V I × V I) : (α z τ).1 = X z := by
    change (γ z (projIcc (-r) r hab τ)).1 = (γ z tτ).1
    rw [show projIcc (-r) r hab τ = tτ from projIcc_of_mem hab tτ.2]
  have hL : (ContinuousLinearMap.fst ℝ (V I) (V I)).comp
      (ContinuousLinearMap.id ℝ (V I × V I) + ((tτ : ℝ) - (t₀ : ℝ)) • D) =
        (ContinuousLinearMap.fst ℝ (V I) (V I) + τ • ContinuousLinearMap.snd ℝ (V I) (V I)) := by
    apply ContinuousLinearMap.ext
    intro p
    change p.1 + (τ - 0) • p.2 = p.1 + τ • p.2
    rw [sub_zero]
  have hXDer : HasFDerivAt X (ContinuousLinearMap.fst ℝ (V I) (V I) +
      τ • ContinuousLinearMap.snd ℝ (V I) (V I)) z₀ := by
    rw [← hL]
    exact (ContinuousLinearMap.fst ℝ (V I) (V I)).hasFDerivAt.comp z₀ (hDer tτ)
  let i : V I → V I × V I := fun y => (y, 0)
  have hi : Tendsto i (𝓝 x) (𝓝 z₀) := (continuous_id.prodMk continuous_const).continuousAt
  have hTimeSub : Icc (0 : ℝ) τ ⊆ Ioo (-r) r :=
    fun _ ht => ⟨by linarith [ht.1], ht.2.trans_lt hτr⟩
  have hStationary : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) τ, α (y, 0) t = (y, 0) := by
    filter_upwards [hi.eventually hInit, hi.eventually hAgree] with y hy hFyz
    have hZero : F (y, 0) = 0 := hFyz.trans (coordinateGeodesicVectorField_zero_velocity g y)
    have hα : Continuous (α (y, 0)) := (γ (y, 0)).continuous.comp continuous_projIcc
    have hSol := eqOn_of_smooth_autonomous_ode (hF.of_le (by simp)) hα.continuousOn
      continuous_const.continuousOn hy.2 (fun t _ => hZero.symm ▸ hasDerivAt_const t (y, 0))
      (show 0 ∈ Ioo (-r) r from ⟨by linarith, hr⟩) hy.1
    exact fun t ht => hSol (Ioo_subset_Icc_self (hTimeSub ht))
  have hOde : ∀ᶠ z in 𝓝 z₀, α z 0 = z ∧
      ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt (α z) (G (α z t)) t := by
    filter_upwards [hInit, hP] with z hz hPz
    refine ⟨hz.1, fun t ht => ?_⟩
    have htδ : dist t 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hτδ
    have hMatch : F (α z t) = coordinateGeodesicVectorField g (α z t) := hPT hPz (hTime htδ)
    change HasDerivAt (α z) (coordinateGeodesicVectorField g (α z t)) t
    exact hMatch ▸ hz.2 t (hTimeSub ht)
  refine ⟨τ, hτ, X, hγ.mono (fun z hz => L.contDiff.contDiffAt.comp z hz), ?_, hXDer, ?_⟩
  · exact hStationary.mono fun y hy => (hValue (y, 0)).symm.trans
      (congrArg Prod.fst (hy τ ⟨hτ.le, le_rfl⟩))
  · filter_upwards [hStationary, hi.eventually hγ, hi.eventually (eventually_eventually_nhds.mpr hOde)]
      with y hy hγy hOdey
    intro W hW
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.mp hW
    have hγNear : ∀ᶠ z in 𝓝 (y, (0 : V I)), γ z ∈ ball (γ (y, 0)) η :=
      hγy.continuousAt.eventually (ball_mem_nhds _ hη)
    filter_upwards [hOdey, hγNear] with z hz hzγ
    refine ⟨α z, hz.1, hValue z, fun t ht => ⟨hz.2 t ht, hηW ?_⟩⟩
    rw [mem_ball, ← hy t ht]
    exact (ContinuousMap.dist_apply_le_dist (f := γ z) (g := γ (y, 0)) (q t)).trans_lt hzγ

theorem exists_coordinateGeodesic_endpoint_at_zero_velocity
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∃ (τ : ℝ), 0 < τ ∧ ∃ X : V I × V I → V I,
      (∀ᶠ p in 𝓝 (x, 0), ContDiffAt ℝ ∞ X p) ∧
      (∀ᶠ y in 𝓝 x, X (y, 0) = y) ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (V I) (V I) +
        τ • ContinuousLinearMap.snd ℝ (V I) (V I)) (x, 0) ∧
      ∀ᶠ z in 𝓝 (x, 0), ∃ α : ℝ → V I × V I,
        α 0 = z ∧ (α τ).1 = X z ∧
        ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt α (coordinateGeodesicVectorField g (α t)) t := by
  obtain ⟨τ, hτ, X, hs, h0, hd, hStay⟩ :=
    exists_coordinateGeodesic_endpoint_at_zero_velocity_with_trajectory_control g hU x hx hDet hg
  refine ⟨τ, hτ, X, hs, h0, hd, ?_⟩
  exact (hStay.self_of_nhds univ univ_mem).mono fun _ ⟨α, hInit, hEnd, h⟩ =>
    ⟨α, hInit, hEnd, fun t ht => (h t ht).1⟩

/-- Affine time rescaling of a geodesic rescales its velocity by the same factor. -/
theorem coordinateGeodesic_hasDerivAt_rescale (g : V I → Matrix I I ℝ) (a : ℝ)
    (α : ℝ → V I × V I) (t : ℝ)
    (h : HasDerivAt α (coordinateGeodesicVectorField g (α (a * t))) (a * t)) :
    HasDerivAt (fun s => ((α (a * s)).1, a • (α (a * s)).2))
      (coordinateGeodesicVectorField g ((α (a * t)).1, a • (α (a * t)).2)) t := by
  let B := (ContinuousLinearMap.fst ℝ (V I) (V I)).prod
    (a • ContinuousLinearMap.snd ℝ (V I) (V I))
  have hB (z : V I × V I) : B (a • coordinateGeodesicVectorField g z) =
      coordinateGeodesicVectorField g (B z) := by
    have hC : coordinateConnectionMatrix (coordinateChristoffel g z.1) (a • z.2) =
        a • coordinateConnectionMatrix (coordinateChristoffel g z.1) z.2 := by
      ext i j
      simp [coordinateConnectionMatrix, Finset.mul_sum, mul_assoc]
    change ((a • z.2), a • (a • -((coordinateConnectionMatrix (coordinateChristoffel g z.1) z.2) *ᵥ z.2))) =
      (a • z.2, -((coordinateConnectionMatrix (coordinateChristoffel g z.1) (a • z.2)) *ᵥ (a • z.2)))
    rw [hC, Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_neg, ← smul_neg]
  have hα : HasDerivAt (fun s => α (a * s))
        (a • coordinateGeodesicVectorField g (α (a * t))) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using h.scomp t ((hasDerivAt_id t).const_mul a)
  have hβ := B.hasFDerivAt.comp_hasDerivAt t hα
  rw [hB] at hβ
  exact hβ

set_option maxHeartbeats 1400000 in
/-- The coordinate exponential is a smooth endpoint map near zero initial
velocity, fixing the zero section and having differential `(δx, δv) ↦ δx + δv`. -/
theorem exists_coordinateExponentialMap_with_trajectory_control
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∃ X : V I × V I → V I,
      (∀ᶠ p in 𝓝 (x, 0), ContDiffAt ℝ ∞ X p) ∧
      (∀ᶠ y in 𝓝 x, X (y, 0) = y) ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (V I) (V I) +
        ContinuousLinearMap.snd ℝ (V I) (V I)) (x, 0) ∧
      ∀ᶠ y in 𝓝 x, coordinateGeodesicEndpointsStayNear g X y 1 := by
  obtain ⟨τ, hτ, Xτ, hSmooth, hZero, hDer, hStay⟩ :=
    exists_coordinateGeodesic_endpoint_at_zero_velocity_with_trajectory_control g hU x hx hDet hg
  let P := ContinuousLinearMap.fst ℝ (V I) (V I)
  let Q := ContinuousLinearMap.snd ℝ (V I) (V I)
  let B := P.prod (τ⁻¹ • Q)
  let X := Xτ ∘ B
  have hB₀ : B (x, 0) = (x, 0) := by simp [B, P, Q]
  have hBT : Tendsto B (𝓝 (x, 0)) (𝓝 (x, 0)) := by
    simpa only [hB₀] using B.continuous.continuousAt.tendsto (x := (x, (0 : V I)))
  have hD : HasFDerivAt X (P + Q) (x, 0) := by
    have h := (hB₀.symm ▸ hDer).comp (x, 0) B.hasFDerivAt
    have hL : (P + τ • Q).comp B = P + Q := by
      apply ContinuousLinearMap.ext
      intro p
      change p.1 + τ • (τ⁻¹ • p.2) = p.1 + p.2
      rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    rwa [hL] at h
  refine ⟨X, ?_, ?_, hD, ?_⟩
  · filter_upwards [hBT.eventually hSmooth] with z hz
    exact hz.comp z B.contDiff.contDiffAt
  · filter_upwards [hZero] with y hy
    simpa [X, B, P, Q] using hy
  · let C := P.prod (τ • Q)
    filter_upwards [hStay] with y hy
    intro W hW
    have hC₀ : C (y, 0) = (y, 0) := by simp [C, P, Q]
    have hBW₀ : B (y, 0) = (y, 0) := by simp [B, P, Q]
    have hW' : C ⁻¹' W ∈ 𝓝 (y, (0 : V I)) :=
      C.continuous.continuousAt.preimage_mem_nhds (by rwa [hC₀])
    have hTB : Tendsto B (𝓝 (y, (0 : V I))) (𝓝 (y, (0 : V I))) := by
      simpa only [hBW₀] using B.continuous.continuousAt.tendsto (x := (y, (0 : V I)))
    filter_upwards [hTB.eventually (hy (C ⁻¹' W) hW')] with z hz
    obtain ⟨α, hα₀, hατ, hα⟩ := hz
    refine ⟨fun t => ((α (τ * t)).1, τ • (α (τ * t)).2), ?_, ?_, ?_⟩
    · change ((α (τ * 0)).1, τ • (α (τ * 0)).2) = z
      rw [mul_zero, hα₀]
      change (z.1, τ • (τ⁻¹ • z.2)) = z
      rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    · change (α (τ * 1)).1 = Xτ (B z)
      rw [mul_one]
      exact hατ
    · intro t ht
      have hT := hα (τ * t) ⟨mul_nonneg hτ.le ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hτ.le⟩
      exact ⟨coordinateGeodesic_hasDerivAt_rescale g τ α t hT.1, hT.2⟩

theorem exists_coordinateExponentialMap
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∃ X : V I × V I → V I,
      (∀ᶠ p in 𝓝 (x, 0), ContDiffAt ℝ ∞ X p) ∧
      (∀ᶠ y in 𝓝 x, X (y, 0) = y) ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (V I) (V I) +
        ContinuousLinearMap.snd ℝ (V I) (V I)) (x, 0) ∧
      ∀ᶠ z in 𝓝 (x, 0), ∃ α : ℝ → V I × V I,
        α 0 = z ∧ (α 1).1 = X z ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt α (coordinateGeodesicVectorField g (α t)) t := by
  obtain ⟨X, hs, h0, hd, hStay⟩ := exists_coordinateExponentialMap_with_trajectory_control g hU x hx hDet hg
  exact ⟨X, hs, h0, hd, (hStay.self_of_nhds univ univ_mem).mono fun _ ⟨α, hInit, hEnd, h⟩ =>
    ⟨α, hInit, hEnd, fun t ht => (h t ht).1⟩⟩

end

end Uniruledness.AbelianCover
