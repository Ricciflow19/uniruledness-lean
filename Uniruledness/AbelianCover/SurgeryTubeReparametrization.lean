import Uniruledness.AbelianCover.SurgeryRadialDiffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Align the logarithmic handle coordinate with the outer geodesic radius. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {P V M E F H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace H P] [ChartedSpace K M]

/-- A change of tube coordinates induced by an origin-preserving
smooth radial diffeomorphism of the normal vector space. -/
def IsFramedTubeRadialReparametrization
    (tube tube' : OpenPartialHomeomorph (P × V) M) : Prop :=
  ∃ F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, F 0 = 0 ∧
    (∀ v ≠ (0 : V), ∃ c : ℝ, 0 < c ∧ F v = c • v) ∧
    ∀ p v, (p, v) ∈ tube'.source → tube' (p, v) = tube (p, F v)

/-- A common radius profile for every normal ray, together with smooth
linear behavior near the center. -/
structure FramedTubeRadiusProfile (tube tube' : OpenPartialHomeomorph (P × V) M) where
  radius : ℝ → ℝ
  positive : ∀ s > 0, 0 < radius s
  smooth : ∀ s > 0, ContDiffAt ℝ ∞ radius s
  strictMonoOn : StrictMonoOn radius (Ioi 0)
  surjOn : SurjOn radius (Ioi 0) (Ioi 0)
  linear_near_zero : ∃ δ > 0, ∃ κ > 0, ∀ s ∈ Ioo 0 δ, radius s = κ * s
  normal : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V
  normal_zero : normal 0 = 0
  normal_ray : ∀ (s : ℝ) (v : V), 0 < s → ‖v‖ = 1 → normal (s • v) = radius s • v
  normal_mem_source : ∀ p v, (p, v) ∈ tube'.source → (p, normal v) ∈ tube.source
  tube_apply : ∀ p v, (p, v) ∈ tube'.source → tube' (p, v) = tube (p, normal v)

/-- A common profile gives a positive radial rescaling in each direction. -/
theorem FramedTubeRadiusProfile.isRadialReparametrization {tube tube' : OpenPartialHomeomorph (P × V) M}
    (R : FramedTubeRadiusProfile tube tube') : IsFramedTubeRadialReparametrization tube tube' := by
  refine ⟨R.normal, R.normal_zero, ?_, R.tube_apply⟩
  intro v hv
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hUnit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have hRestore : ‖v‖ • (‖v‖⁻¹ • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  have hRay := R.normal_ray ‖v‖ (‖v‖⁻¹ • v) h hUnit
  rw [hRestore, smul_smul, ← div_eq_mul_inv] at hRay
  exact ⟨_, div_pos (R.positive _ h) h, hRay⟩

/-- The same radius extends smoothly across the center of the dual handle. -/
theorem FramedTubeRadiusProfile.exists_handleDiffeomorph {tube tube' : OpenPartialHomeomorph (P × V) M}
    (R : FramedTubeRadiusProfile tube tube')
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (q : sphere (0 : V) 1) :
    ∃ G : W ≃ₘ^∞⟮𝓘(ℝ, W), 𝓘(ℝ, W)⟯ W, G 0 = 0 ∧
      ∀ (s : ℝ) (p : sphere (0 : W) 1), 0 < s → G (s • (p : W)) = R.radius s • (p : W) := by
  obtain ⟨δ, hδ, κ, hκ, hLin⟩ := R.linear_near_zero
  exact exists_radialDiffeomorph_partner R.normal q R.radius R.normal_zero
    (fun s hs => R.normal_ray s q hs (mem_sphere_zero_iff_norm.mp q.2))
    R.positive R.smooth R.strictMonoOn R.surjOn hδ hκ hLin

/-- A framed tube can use the logarithmic cap coordinate near the handle
and still use the exact original geodesic radius on its outer collar.
The change is smooth through the normal zero section. -/
theorem exists_surgeryTube_reparametrized_withRadius
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (tube : OpenPartialHomeomorph (P × V) M) {ε R : ℝ} (hε : 0 < ε) (hR : 2 * ε ≤ R) (d : ℝ)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hSmooth : ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube tube.source)
    (hInverse : ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube.symm tube.target) :
    ∃ (r : ℝ → ℝ) (tube' : OpenPartialHomeomorph (P × V) M), ContDiff ℝ ∞ r ∧ StrictMono r ∧ range r = Ioi 0 ∧
      tube'.source = univ ×ˢ ball (0 : V) (Real.exp (R - d)) ∧ tube'.target = tube.target ∧
      Nonempty (FramedTubeRadiusProfile tube tube') ∧
      ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube' tube'.source ∧
      ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube'.symm tube'.target ∧
      (∀ p s v, ‖v‖ = 1 → tube' (p, Real.exp s • v) = tube (p, r (s + d) • v)) ∧
      ∀ p s v, 2 * ε ≤ s + d → ‖v‖ = 1 → tube' (p, Real.exp s • v) = tube (p, (s + d) • v) := by
  obtain ⟨κ, r, F, hκ, hr, hrMono, hrange, hInner, hOuter, hF₀, hVec, hRad⟩ :=
    exists_surgeryRadialDiffeomorph (V := V) hε d
  let F' := (OpenPartialHomeomorph.refl P).prod F.toHomeomorph.toOpenPartialHomeomorph
  let tube' := F'.trans tube
  have hFSource : F'.source = univ := univ_prod_univ
  have hFTarget : F'.target = univ := univ_prod_univ
  have hPosR : 0 < R := (mul_pos zero_lt_two hε).trans_le hR
  have hNorm (v : V) : ‖F v‖ < R ↔ ‖v‖ < Real.exp (R - d) := by
    by_cases h0 : v = 0
    · subst v
      simp only [hF₀, norm_zero, hPosR, Real.exp_pos]
    · have hv : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hv' : 0 < r (Real.log ‖v‖ + d) := by
        have h : r (Real.log ‖v‖ + d) ∈ range r := mem_range_self _
        rwa [hrange] at h
      have hCompare : r (Real.log ‖v‖ + d) < r R ↔ ‖v‖ < Real.exp (R - d) := by
        rw [hrMono.lt_iff_lt, ← Real.log_lt_iff_lt_exp hv]
        constructor <;> intro h <;> linarith
      rw [hOuter R hR] at hCompare
      rw [hVec v h0, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hv' hv), div_mul_cancel₀ _ hv.ne']
      exact hCompare
  have hSource : tube'.source = univ ×ˢ ball (0 : V) (Real.exp (R - d)) := by
    rw [OpenPartialHomeomorph.trans_source F' tube, hFSource, univ_inter, hTube]
    ext ⟨p, v⟩
    change (True ∧ F v ∈ ball (0 : V) R) ↔ (True ∧ v ∈ ball (0 : V) (Real.exp (R - d)))
    simp only [mem_ball, dist_zero_right, true_and]
    exact hNorm v
  have hTarget : tube'.target = tube.target := by
    rw [OpenPartialHomeomorph.trans_target F' tube, hFTarget, preimage_univ, inter_univ]
  have hFSmooth : ContMDiff (I.prod (𝓘(ℝ, V))) (I.prod (𝓘(ℝ, V))) ∞ F' :=
    contMDiff_id.prodMap F.contMDiff
  have hFInv : ContMDiff (I.prod (𝓘(ℝ, V))) (I.prod (𝓘(ℝ, V))) ∞ F'.symm :=
    contMDiff_id.prodMap F.symm.contMDiff
  have hEnd (p : P) (s : ℝ) (v : V) (hv : ‖v‖ = 1) :
      tube' (p, Real.exp s • v) = tube (p, r (s + d) • v) := by
    change tube (p, F (Real.exp s • v)) = _
    rw [hRad s v hv]
  let φ (s : ℝ) := r (Real.log s + d)
  have hPos (s : ℝ) (_ : 0 < s) : 0 < φ s := by
    have h : φ s ∈ range r := mem_range_self _
    rwa [hrange] at h
  have hSm (s : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ φ s :=
    hr.contDiffAt.comp s ((Real.contDiffAt_log.mpr hs.ne').add contDiffAt_const)
  have hMono : StrictMonoOn φ (Ioi 0) := by
    intro x hx y hy hxy
    exact hrMono (show Real.log x + d < Real.log y + d from by linarith only [Real.log_lt_log hx hxy])
  have hSurj : SurjOn φ (Ioi 0) (Ioi 0) := by
    intro s hs
    rw [← hrange] at hs
    obtain ⟨t, rfl⟩ := hs
    refine ⟨Real.exp (t - d), Real.exp_pos _, ?_⟩
    simp only [φ, Real.log_exp, sub_add_cancel]
  have hLinear : ∃ δ > 0, ∃ k > 0, ∀ s ∈ Ioo 0 δ, φ s = k * s := by
    refine ⟨Real.exp (ε - d), Real.exp_pos _, κ * Real.exp d, mul_pos hκ (Real.exp_pos _), ?_⟩
    intro s hs
    have hlog := (Real.log_lt_iff_lt_exp hs.1).mpr hs.2
    change r (Real.log s + d) = _
    rw [hInner _ (by linarith), Real.exp_add, Real.exp_log hs.1]
    ring
  have hRay (s : ℝ) (v : V) (hs : 0 < s) (hv : ‖v‖ = 1) : F (s • v) = φ s • v := by
    calc
      F (s • v) = F (Real.exp (Real.log s) • v) := by rw [Real.exp_log hs]
      _ = φ s • v := hRad (Real.log s) v hv
  let A : FramedTubeRadiusProfile tube tube' := ⟨φ, hPos, hSm, hMono, hSurj, hLinear, F, hF₀, hRay,
    fun _ _ h => h.2, fun _ _ _ => rfl⟩
  refine ⟨r, tube', hr, hrMono, hrange, hSource, hTarget, ⟨A⟩,
    hSmooth.comp hFSmooth.contMDiffOn (fun _ hx => hx.2),
    hFInv.comp_contMDiffOn (hInverse.mono inter_subset_left), hEnd, ?_⟩
  intro p s v hs hv
  rw [hEnd p s v hv, hOuter _ hs]

/-- A framed tube can use the logarithmic cap coordinate near the handle
and still use the exact original geodesic radius on its outer collar.
The change is smooth through the normal zero section. -/
theorem exists_surgeryTube_reparametrized
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (tube : OpenPartialHomeomorph (P × V) M) {ε R : ℝ} (hε : 0 < ε) (hR : 2 * ε ≤ R) (d : ℝ)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hSmooth : ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube tube.source)
    (hInverse : ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube.symm tube.target) :
    ∃ (r : ℝ → ℝ) (tube' : OpenPartialHomeomorph (P × V) M), ContDiff ℝ ∞ r ∧ StrictMono r ∧ range r = Ioi 0 ∧
      tube'.source = univ ×ˢ ball (0 : V) (Real.exp (R - d)) ∧ tube'.target = tube.target ∧
      IsFramedTubeRadialReparametrization tube tube' ∧
      ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube' tube'.source ∧
      ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube'.symm tube'.target ∧
      (∀ p s v, ‖v‖ = 1 → tube' (p, Real.exp s • v) = tube (p, r (s + d) • v)) ∧
      ∀ p s v, 2 * ε ≤ s + d → ‖v‖ = 1 → tube' (p, Real.exp s • v) = tube (p, (s + d) • v) := by
  obtain ⟨r, tube', hr, hm, hrange, hSrc, hTarget, ⟨A⟩, hSm, hInv, hInner, hOuter⟩ :=
    exists_surgeryTube_reparametrized_withRadius I J tube hε hR d hTube hSmooth hInverse
  exact ⟨r, tube', hr, hm, hrange, hSrc, hTarget, A.isRadialReparametrization, hSm, hInv, hInner, hOuter⟩

end

end Uniruledness.AbelianCover
