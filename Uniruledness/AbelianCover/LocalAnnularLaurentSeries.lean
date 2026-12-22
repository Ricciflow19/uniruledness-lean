import Uniruledness.AbelianCover.PlaneCoordinateCutoff
import Uniruledness.AbelianCover.AnnularLaurentExpansion

/-!
# Laurent expansions on bounded open annuli, including disks
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Any two positive contours in the given open annulus compute the
same Laurent coefficient. -/
theorem annularLaurentCoefficient_eq_on_openAnnulus {f : ℂ → E} {l R r s : ℝ}
    (hf : DifferentiableOn ℂ f (complexOpenAnnulus l R))
    (hr : 0 < r) (hs : 0 < s) (hlr : l < r) (hls : l < s) (hrR : r < R) (hsR : s < R) (m : ℤ) :
    annularLaurentCoefficient f r m = annularLaurentCoefficient f s m := by
  have h (a b : ℝ) (ha : 0 < a) (hl : l < a) (hR : b < R) (hab : a ≤ b) :
      annularLaurentCoefficient f b m = annularLaurentCoefficient f a m := by
    apply annularLaurentCoefficient_eq_of_differentiable ha hab _ m
    intro z hz
    have hz' : z ∈ complexOpenAnnulus l R :=
      ⟨hl.trans_le (not_lt.mp fun hh => hz.2 (mem_ball_zero_iff.mpr hh)),
        (mem_closedBall_zero_iff.mp hz.1).trans_lt hR⟩
    exact (hf z hz').differentiableAt ((complexOpenAnnulus_isOpen l R).mem_nhds hz')
  exact (le_total r s).elim (fun hrs => (h r s hr hlr hsR hrs).symm) (fun hsr => h s r hs hls hrR hsr)

omit [CompleteSpace E] in
/-- Filling in the origin of the open annulus forces every negative
coefficient to vanish. -/
theorem annularLaurentCoefficient_eq_zero_of_filled_annulus {f : ℂ → E} {l R r : ℝ}
    (hf : DifferentiableOn ℂ f (complexOpenAnnulus l R)) (hl : l < 0)
    (hr : 0 ≤ r) (hrR : r < R) {m : ℤ} (hm : m < 0) :
    annularLaurentCoefficient f r m = 0 := by
  let n := (-m - 1).toNat
  have hn : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
  have hSub : closedBall (0 : ℂ) r ⊆ complexOpenAnnulus l R := fun z hz =>
    ⟨hl.trans_le (norm_nonneg z), (mem_closedBall_zero_iff.mp hz).trans_lt hrR⟩
  have hD : DifferentiableOn ℂ (fun z : ℂ => z ^ n • f z) (closedBall 0 r) :=
    (differentiable_id.pow n).differentiableOn.smul (hf.mono hSub)
  have hI : (∮ z in C(0, r), z ^ n • f z) = 0 :=
    (hD.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr
  unfold annularLaurentCoefficient
  simp_rw [← hn, zpow_natCast, hI, smul_zero]

set_option maxHeartbeats 5400000 in
/-- The Laurent series on an open annulus converges at every nonzero
point, using any one positive interior contour for its coefficients. -/
theorem localAnnularLaurent_hasSum {f : ℂ → E} {l R t : ℝ}
    (hf : DifferentiableOn ℂ f (complexOpenAnnulus l R))
    (ht : 0 < t) (hlt : l < t) (htR : t < R)
    {w : ℂ} (hw : w ∈ complexOpenAnnulus l R) (hw₀ : w ≠ 0) :
    HasSum (fun n : ℤ => w ^ n • annularLaurentCoefficient f t n) (f w) := by
  have hNorm := norm_pos_iff.mpr hw₀
  have hw₁ : l < ‖w‖ := hw.1
  have hw₂ : ‖w‖ < R := hw.2
  let r := (max 0 l + ‖w‖) / 2
  let s := (‖w‖ + R) / 2
  have hMax : max 0 l < ‖w‖ := max_lt_iff.mpr ⟨hNorm, hw₁⟩
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) l]
  have hs : 0 < s := by dsimp [s]; linarith
  have hlr : l < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) l]
  have hrw : r < ‖w‖ := by dsimp [r]; linarith
  have hws : ‖w‖ < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hInt (u : ℝ) (hu : 0 < u) (hlu : l < u) (huR : u < R) :
      CircleIntegrable f 0 u := by
    apply ContinuousOn.circleIntegrable hu.le
    apply hf.continuousOn.mono
    intro z hz
    have he : ‖z‖ = u := by simpa using mem_sphere_iff_norm.mp hz
    exact ⟨he.symm ▸ hlu, he.symm ▸ huR⟩
  have hEq (n : ℤ) : annularLaurentCoefficient f s n = annularLaurentCoefficient f t n :=
    annularLaurentCoefficient_eq_on_openAnnulus hf hs ht (hw₁.trans hws) hlt hsR htR n
  have hEq' (n : ℤ) : annularLaurentCoefficient f r n = annularLaurentCoefficient f t n :=
    annularLaurentCoefficient_eq_on_openAnnulus hf hr ht hlr hlt (hrw.trans hw₂) htR n
  have hp := (annularLaurent_positive_hasSum (hInt s hs (hw₁.trans hws) hsR) hws).summable
  have hn := (annularLaurent_negative_hasSum hr (hInt r hr hlr (hrw.trans hw₂)) hrw).summable
  have hExp (n : ℕ) : w ^ (-((n : ℤ) + 1)) = w⁻¹ ^ (n + 1) := by
    rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
  have hp' : HasSum (fun n : ℕ => w ^ (n : ℤ) • annularLaurentCoefficient f t n)
      (∑' n : ℕ, w ^ n • annularLaurentCoefficient f s n) := by
    simpa only [zpow_natCast, hEq] using hp.hasSum
  have hn' : HasSum (fun n : ℕ => w ^ (-((n : ℤ) + 1)) • annularLaurentCoefficient f t (-((n : ℤ) + 1)))
      (∑' n : ℕ, w⁻¹ ^ (n + 1) • annularLaurentCoefficient f r (-((n : ℤ) + 1))) := by
    simpa only [hExp, hEq'] using hn.hasSum
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => w ^ n • annularLaurentCoefficient f t n) hp' hn'
  have hf' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) s \ ball 0 r) : DifferentiableAt ℂ f z := by
    have hz' : z ∈ complexOpenAnnulus l R :=
      ⟨hlr.trans_le (not_lt.mp fun hh => hz.2 (mem_ball_zero_iff.mpr hh)),
        (mem_closedBall_zero_iff.mp hz.1).trans_lt hsR⟩
    exact (hf z hz').differentiableAt ((complexOpenAnnulus_isOpen l R).mem_nhds hz')
  rwa [annularLaurentExpansion hr hrw hws hf'] at h

end

end Uniruledness.AbelianCover
