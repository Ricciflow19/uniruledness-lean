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
  obtain ⟨_, r, F, _, hr, hrMono, hrange, _, hOuter, hF₀, hVec, hRad⟩ :=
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
  have hRadial : IsFramedTubeRadialReparametrization tube tube' := by
    refine ⟨F, hF₀, ?_, fun _ _ _ => rfl⟩
    intro v hv
    have hrPos : 0 < r (Real.log ‖v‖ + d) := by
      have h : r (Real.log ‖v‖ + d) ∈ range r := mem_range_self _
      rwa [hrange] at h
    exact ⟨r (Real.log ‖v‖ + d) / ‖v‖, div_pos hrPos (norm_pos_iff.mpr hv), hVec v hv⟩
  refine ⟨r, tube', hr, hrMono, hrange, hSource, hTarget, hRadial,
    hSmooth.comp hFSmooth.contMDiffOn (fun _ hx => hx.2),
    hFInv.comp_contMDiffOn (hInverse.mono inter_subset_left), hEnd, ?_⟩
  intro p s v hs hv
  rw [hEnd p s v hv, hOuter _ hs]

end

end Uniruledness.AbelianCover
