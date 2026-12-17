import Uniruledness.AbelianCover.SmoothDolbeaultOneData

/-!
# Compactly supported cutoffs between disks and annuli
-/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff

noncomputable section

/-- A smooth function supported on a compact subset of the outer
plane domain which equals one on the inner domain. -/
structure PlaneCoordinateCutoff (U V : Set ℂ) where
  compact : Set ℂ
  isCompact : IsCompact compact
  subset_outer : compact ⊆ V
  value : ℂ → ℝ
  smooth : ContDiff ℝ ∞ value
  one_inner : ∀ z ∈ U, value z = 1
  zero_off : ∀ z ∉ compact, value z = 0

/-- A cutoff between concentric disks of strictly different radii. -/
def planeCoordinateCutoff_ball {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    PlaneCoordinateCutoff (ball (0 : ℂ) r) (ball (0 : ℂ) R) := by
  let b : ContDiffBump (0 : ℂ) := ⟨r, (r + R) / 2, hr, by linarith⟩
  exact ⟨closedBall 0 b.rOut, isCompact_closedBall _ _,
    closedBall_subset_ball (show b.rOut < R by dsimp [b]; linarith), b, b.contDiff,
    fun z hz => b.one_of_mem_closedBall (ball_subset_closedBall hz),
    fun z hz => b.zero_of_le_dist (le_of_lt (lt_of_not_ge hz))⟩

/-- The open annulus with the specified inner and outer radii. -/
def complexOpenAnnulus (l r : ℝ) : Set ℂ :=
  {z : ℂ | l < ‖z‖ ∧ ‖z‖ < r}

theorem complexOpenAnnulus_isOpen (l r : ℝ) : IsOpen (complexOpenAnnulus l r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem complexOpenAnnulus_mono {l l' r r' : ℝ} (hl : l ≤ l') (hr : r' ≤ r) :
    complexOpenAnnulus l' r' ⊆ complexOpenAnnulus l r :=
  fun _ h => ⟨hl.trans_lt h.1, h.2.trans_le hr⟩

set_option maxHeartbeats 4100000 in
/-- A cutoff supported inside the larger open annulus and equal to
one on the smaller concentric annulus. -/
def planeCoordinateCutoff_annulus {l l' r' r : ℝ} (hl₀ : 0 ≤ l)
    (hl : l < l') (hlr : l' < r') (hr : r' < r) :
    PlaneCoordinateCutoff (complexOpenAnnulus l' r') (complexOpenAnnulus l r) := by
  let b : ContDiffBump (0 : ℂ) := ⟨r', (r' + r) / 2, by linarith, by linarith⟩
  let a : ContDiffBump (0 : ℂ) := ⟨(2 * l + l') / 3, (l + 2 * l') / 3, by linarith, by linarith⟩
  let K := closedBall (0 : ℂ) b.rOut ∩ {z : ℂ | a.rIn ≤ ‖z‖}
  let f (z : ℂ) := b z * (1 - a z)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKV : K ⊆ complexOpenAnnulus l r := by
    intro z hz
    have hOut : ‖z‖ ≤ b.rOut := mem_closedBall_zero_iff.mp hz.1
    have hIn : a.rIn ≤ ‖z‖ := hz.2
    change l < ‖z‖ ∧ ‖z‖ < r
    dsimp [a, b] at hOut hIn
    constructor <;> linarith
  refine ⟨K, hK, hKV, f, b.contDiff.mul (contDiff_const.sub a.contDiff), ?_, ?_⟩
  · intro z hz
    have hIn : l' < ‖z‖ := hz.1
    have hOut : ‖z‖ < r' := hz.2
    have hb : b z = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hOut.le)
    have ha : a z = 0 := a.zero_of_le_dist (by rw [dist_zero_right]; dsimp [a]; linarith)
    simp [f, hb, ha]
  · intro z hz
    by_cases h : z ∈ closedBall (0 : ℂ) b.rOut
    · have ha : ‖z‖ ≤ a.rIn := le_of_lt (lt_of_not_ge (fun h' => hz ⟨h, h'⟩))
      simp [f, a.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ha)]
    · have hb : b z = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge h))
      simp [f, hb]

end

end Uniruledness.AbelianCover
