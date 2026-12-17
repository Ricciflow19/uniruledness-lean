import Uniruledness.AbelianCover.ToricAnalyticFrameLaurentExpansion

/-!
# Laurent coefficients in analytic frames of negative toric twists
-/

namespace Uniruledness.AbelianCover

open Complex Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Cartier regularity inequality for a weight of the negative twist. -/
theorem negativeH_weight_nonneg_iff (k : ℤ) (m : Ray) (b : Fin 6) :
    0 ≤ rayPairing b (toricLaurentExponent m) + liftCoordinates ⟨0, 0, -k⟩ b ↔
      b ∉ negativeHBadRays k m := by
  have hD : liftCoordinates ⟨0, 0, -k⟩ b = if b = 5 then -k else 0 := by
    fin_cases b <;> simp [liftCoordinates]
  change 0 ≤ (ray b).dot m + liftCoordinates ⟨0, 0, -k⟩ b ↔ _
  rw [hD]
  simp only [negativeHBadRays, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  by_cases hb : b = 5 <;> simp [hb, sub_eq_add_neg]

/-- Normal Laurent summability implies summability at each point of the torus. -/
theorem ToricLaurentNormallySummable.summable_at {a : Ray → E} (ha : ToricLaurentNormallySummable a)
    {z : V} (hz : z ∈ torus) :
    Summable (fun m : Ray => toricLaurentMonomial z m • a m) := by
  apply Summable.of_norm
  simpa only [norm_smul, toricLaurentMonomial, toricLaurentRadiusWeight, norm_mul, Complex.norm_zpow,
    mul_comm] using ha (fun i => ‖z i‖) (fun i => norm_pos_iff.mpr (hz i (Finset.mem_univ _)))

/-- The Laurent coefficient of a negative toric twist vanishes when the
weight violates the Cartier inequality on a ray of the overlap. -/
theorem negativeH_analyticFrameCoefficient_eq_zero (k : ℤ) (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) {f : V → E}
    (hf : DifferentiableOn ℂ f (puncturedCoordinates (toricCechPuncturedCoordinates i J)))
    (m : Ray) (hm : J ∈ excludedCechFaces (negativeHBadRays k m)) :
    toricLaurentCoefficient (toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i f)
      (toricLaurentChartExponentEquiv 0 m) = 0 := by
  by_contra h
  obtain ⟨_, b, hb, hFace⟩ := mem_excludedCechFaces.mp hm
  have hGood := toricLaurent_normalizeFrame_support (liftCoordinates ⟨0, 0, -k⟩) J hi hf m h
    b (mem_cechCommonRays.mpr hFace)
  exact (negativeH_weight_nonneg_iff k m b).mp hGood hb

/-- Coefficients supported away from the excluded faces of a negative
twist give holomorphic sections in the Cartier frame of the overlap. -/
theorem negativeH_analyticLaurentFrameSection_differentiableOn
    (k : ℤ) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) {a : Ray → E}
    (ha : ToricLaurentNormallySummable (a ∘ (toricLaurentChartExponentEquiv 0).symm))
    (hZero : ∀ m, J ∈ excludedCechFaces (negativeHBadRays k m) → a m = 0) :
    DifferentiableOn ℂ (toricAnalyticLaurentFrameSection (liftCoordinates ⟨0, 0, -k⟩) i a)
      (puncturedCoordinates (toricCechPuncturedCoordinates i J)) := by
  apply toricAnalyticLaurentFrameSection_differentiableOn _ J i ha
  intro m hm b hb
  apply (negativeH_weight_nonneg_iff k m b).mpr
  intro hBad
  exact hm (hZero m (mem_excludedCechFaces.mpr ⟨⟨i, hi⟩, b, hBad, mem_cechCommonRays.mp hb⟩))

end

end Uniruledness.AbelianCover
