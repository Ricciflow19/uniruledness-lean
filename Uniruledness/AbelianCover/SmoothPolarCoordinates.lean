import Uniruledness.AbelianCover.SmoothSphereNormalization

/-! Polar coordinates give smooth inverse maps away from the origin.
They are used to represent circle homotopies on planar annuli. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} [Fact (finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- The polar-coordinate map extended at zero by choosing a unit direction. -/
def polarCoordinates (p : Sphere E) (x : E) : ℝ × Sphere E := (‖x‖, sphereNormalize p x)

omit [FiniteDimensional ℝ E] in
/-- Multiplying radius and direction recovers the vector. -/
theorem polarCoordinates_left_inv (p : Sphere E) (x : E) :
    (polarCoordinates p x).1 • (polarCoordinates p x).2.val = x := by
  by_cases hx : x = 0
  · simp [polarCoordinates, hx]
  · simp [polarCoordinates, sphereNormalize, hx, smul_smul, norm_ne_zero_iff.mpr hx]

omit [FiniteDimensional ℝ E] in
/-- At a positive radius, polar coordinates recover both factors. -/
theorem polarCoordinates_smul (p q : Sphere E) {t : ℝ} (ht : 0 < t) :
    polarCoordinates p (t • q.val) = (t, q) := by
  have hNorm : ‖t • q.val‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mem_sphere_zero_iff_norm.mp q.property, mul_one]
  have hNZ : t • q.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hNorm]; exact ht.ne')
  apply Prod.ext hNorm
  apply Subtype.ext
  simp [polarCoordinates, sphereNormalize, hNZ, hNorm, smul_smul, ht.ne']

/-- Polar coordinates are smooth at every nonzero point,
and their derivative is injective. -/
theorem polarCoordinates_smooth_and_immersive (p : Sphere E) {x : E} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) ((𝓘(ℝ, ℝ)).prod (𝓡 m)) ∞ (polarCoordinates p) x ∧
      Injective (mfderiv 𝓘(ℝ, E) ((𝓘(ℝ, ℝ)).prod (𝓡 m)) (polarCoordinates p) x) := by
  have hPol : ContMDiffAt 𝓘(ℝ, E) ((𝓘(ℝ, ℝ)).prod (𝓡 m)) ∞ (polarCoordinates p) x :=
    (contDiffAt_norm ℝ hx).contMDiffAt.prodMk (sphereNormalize_contMDiffAt p hx)
  let f (q : ℝ × Sphere E) := q.1 • q.2.val
  have hf : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 m)) 𝓘(ℝ, E) ∞ f :=
    contMDiff_fst.smul (contMDiff_coe_sphere.comp contMDiff_snd)
  have hID : f ∘ polarCoordinates p = id := funext (polarCoordinates_left_inv p)
  have hD := mfderiv_comp x ((hf (polarCoordinates p x)).mdifferentiableAt (by simp))
    (hPol.mdifferentiableAt (by simp))
  rw [hID, mfderiv_id] at hD
  have hLeft : LeftInverse (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 m)) 𝓘(ℝ, E) f (polarCoordinates p x))
      (mfderiv 𝓘(ℝ, E) ((𝓘(ℝ, ℝ)).prod (𝓡 m)) (polarCoordinates p) x) :=
    fun v => DFunLike.congr_fun hD.symm v
  exact ⟨hPol, hLeft.injective⟩

end

end Uniruledness.AbelianCover
