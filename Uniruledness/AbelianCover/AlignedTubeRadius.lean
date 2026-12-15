import Uniruledness.AbelianCover.SurgeryTubeReparametrization

/-! The disk and annulus determined by a profile in an aligned tube. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {P V M N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace P] [TopologicalSpace M]
  {tube tube' : OpenPartialHomeomorph (P × V) M}

private theorem norm_smul_unit (s : ℝ) (hs : 0 ≤ s) {q : V} (hq : ‖q‖ = 1) :
    ‖s • q‖ = s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hq, mul_one]

/-- The old radial coordinate of a ray in a reparametrized tube is its
profile radius, which stays inside the old tube. -/
theorem FramedTubeRadiusProfile.radius_lt_of_ray (A : FramedTubeRadiusProfile tube tube')
    {R R' s : ℝ} (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hTube' : tube'.source = univ ×ˢ ball (0 : V) R')
    (p : P) (q : V) (hq : ‖q‖ = 1) (hs : 0 < s) (hs' : s < R') :
    A.radius s < R := by
  have hIn : (p, s • q) ∈ tube'.source := by
    rw [hTube']
    exact ⟨mem_univ _, mem_ball_zero_iff.mpr ((norm_smul_unit s hs.le hq).trans_lt hs')⟩
  have h := A.normal_mem_source p _ hIn
  rw [hTube, A.normal_ray s q hs hq] at h
  exact (norm_smul_unit _ (A.positive s hs).le hq).symm.trans_lt (mem_ball_zero_iff.mp h.2)

/-- On the common disk, a ray in the reparametrized tube maps
to the same direction and the profile radius in the aligned tube. -/
theorem FramedTubeRadiusProfile.aligned_ray (A : FramedTubeRadiusProfile tube tube')
    {R R' s : ℝ} (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hTube' : tube'.source = univ ×ˢ ball (0 : V) R')
    (D : M → N) (T : P × V → N)
    (hD : ∀ p v, ‖v‖ ≤ R → D (tube (p, v)) = T (p, v))
    (p : P) (q : V) (hq : ‖q‖ = 1) (hs : 0 < s) (hs' : s < R') :
    D (tube' (p, s • q)) = T (p, A.radius s • q) := by
  have hIn : (p, s • q) ∈ tube'.source := by
    rw [hTube']
    exact ⟨mem_univ _, mem_ball_zero_iff.mpr ((norm_smul_unit s hs.le hq).trans_lt hs')⟩
  rw [A.tube_apply p _ hIn, A.normal_ray s q hs hq]
  exact hD p _ ((norm_smul_unit _ (A.positive s hs).le hq).trans_le
    (A.radius_lt_of_ray hTube hTube' p q hq hs hs').le)

/-- The closed disk removed in the PSC surgery corresponds exactly to the
closed disk with the profile radius in the original framed tube. -/
theorem FramedTubeRadiusProfile.aligned_closedDisk (A : FramedTubeRadiusProfile tube tube')
    {R R' a : ℝ} (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hTube' : tube'.source = univ ×ˢ ball (0 : V) R')
    (D : M → N) (T : P × V → N)
    (hD : ∀ p v, ‖v‖ ≤ R → D (tube (p, v)) = T (p, v))
    (ha : 0 < a) (haR : a < R') :
    D '' (tube' '' (univ ×ˢ closedBall (0 : V) a)) =
      T '' (univ ×ˢ closedBall (0 : V) (A.radius a)) := by
  have him := radialDiffeomorph_image_closedBall A.normal A.radius A.positive A.strictMonoOn
    A.normal_zero A.normal_ray ha
  have hIn (p : P) (v : V) (hv : v ∈ closedBall (0 : V) a) : (p, v) ∈ tube'.source := by
    rw [hTube']
    exact ⟨mem_univ _, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans_lt haR)⟩
  have hEq (p : P) (v : V) (hv : v ∈ closedBall (0 : V) a) :
      D (tube' (p, v)) = T (p, A.normal v) := by
    have hz := A.normal_mem_source p v (hIn p v hv)
    rw [hTube] at hz
    rw [A.tube_apply p v (hIn p v hv)]
    exact hD p _ (mem_ball_zero_iff.mp hz.2).le
  ext z
  constructor
  · rintro ⟨_, ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩, rfl⟩
    refine ⟨(p, A.normal v), ⟨mem_univ _, ?_⟩, (hEq p v hv).symm⟩
    rw [← him]
    exact mem_image_of_mem _ hv
  · rintro ⟨⟨p, w⟩, ⟨_, hw⟩, rfl⟩
    change w ∈ closedBall (0 : V) (A.radius a) at hw
    rw [← him] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨tube' (p, v), ⟨(p, v), ⟨mem_univ _, hv⟩, rfl⟩, hEq p v hv⟩

end

end Uniruledness.AbelianCover
