import Uniruledness.AbelianCover.ToricLaurentCoefficients

/-!
# Holomorphic extension forces Laurent support restrictions
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A Laurent coefficient of an entire function vanishes at every
negative index. -/
theorem annularLaurentCoefficient_eq_zero_of_entire {f : ℂ → E} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 ≤ r) {m : ℤ} (hm : m < 0) :
    annularLaurentCoefficient f r m = 0 := by
  let n := (-m - 1).toNat
  have hn : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
  have hD : Differentiable ℂ (fun z : ℂ => z ^ n • f z) :=
    (differentiable_id.pow n).smul hf
  have hI : (∮ z in C(0, r), z ^ n • f z) = 0 :=
    hD.differentiableOn.diffContOnCl.circleIntegral_eq_zero hr
  unfold annularLaurentCoefficient
  simp_rw [← hn, zpow_natCast, hI, smul_zero]

/-- If a coordinate can be filled, its negative Laurent coefficients vanish. -/
theorem toricCoordinateLaurentStep_eq_zero_of_filled {n : ℕ}
    {J : Finset (Fin n)} {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (puncturedCoordinates J))
    {i : Fin n} (hi : i ∉ J) {r : ℝ} (hr : 0 ≤ r) {m : ℤ} (hm : m < 0) :
    EqOn (toricCoordinateLaurentStep i r m f) 0 (puncturedCoordinates (J.erase i)) := by
  intro x hx
  apply annularLaurentCoefficient_eq_zero_of_entire _ hr hm
  intro z
  have hmem : Function.update x i z ∈ puncturedCoordinates J := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simpa only [Function.update_of_ne hji] using hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  exact ((hf _ hmem).differentiableAt ((isOpen_puncturedCoordinates J).mem_nhds hmem)).comp z
    ((differentiable_coordinate_update i x) z)

private theorem toricCoordinateLaurentStep_preserves_zero {n : ℕ}
    {J : Finset (Fin n)} {f : (Fin n → ℂ) → E}
    (hf : EqOn f 0 (puncturedCoordinates J))
    (i : Fin n) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i r m f) 0 (puncturedCoordinates (J.erase i)) := by
  intro x hx
  have h := (toricCoordinateLaurentStep_congr hf i hr m) hx
  rw [h]
  simp [toricCoordinateLaurentStep, annularLaurentCoefficient, circleIntegral]

/-- List the three exponents of a toric Laurent monomial. -/
def toricLaurentExponent (m : Ray) : Fin 3 → ℤ :=
  ![m.x, m.y, m.z]

set_option maxHeartbeats 8100000 in
/-- The Laurent series of a holomorphic section on a standard mixed
coordinate domain has no negative exponent along any filled coordinate. -/
theorem toricLaurentCoefficientAtRadii_eq_zero_of_filled {J : Finset (Fin 3)}
    {f : V → E} (hf : DifferentiableOn ℂ f (puncturedCoordinates J))
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (m : Ray)
    {i : Fin 3} (hi : i ∉ J) (hm : toricLaurentExponent m i < 0) :
    toricLaurentCoefficientAtRadii f r m = 0 := by
  let f₂ := toricCoordinateLaurentStep 2 (r 2) m.z f
  let f₁ := toricCoordinateLaurentStep 1 (r 1) m.y f₂
  have hD₂ : DifferentiableOn ℂ f₂ (puncturedCoordinates (J.erase 2)) :=
    toricCoordinateLaurentStep_differentiableOn hf 2 (hr 2) m.z
  have hD₁ : DifferentiableOn ℂ f₁ (puncturedCoordinates ((J.erase 2).erase 1)) :=
    toricCoordinateLaurentStep_differentiableOn hD₂ 1 (hr 1) m.y
  have h0 : (0 : V) ∈ puncturedCoordinates (((J.erase 2).erase 1).erase 0) := by
    intro j hj
    fin_cases j <;> simp at hj
  fin_cases i
  · have h : (0 : Fin 3) ∉ (J.erase 2).erase 1 := fun hj => hi (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
    exact toricCoordinateLaurentStep_eq_zero_of_filled hD₁ h (hr 0).le hm h0
  · have h : (1 : Fin 3) ∉ J.erase 2 := fun hj => hi (Finset.mem_of_mem_erase hj)
    have h' := toricCoordinateLaurentStep_eq_zero_of_filled hD₂ h (hr 1).le hm
    exact (toricCoordinateLaurentStep_preserves_zero h' 0 (hr 0) m.x) h0
  · have h' := toricCoordinateLaurentStep_eq_zero_of_filled hf hi (hr 2).le hm
    have h'' := toricCoordinateLaurentStep_preserves_zero h' 1 (hr 1) m.y
    exact (toricCoordinateLaurentStep_preserves_zero h'' 0 (hr 0) m.x) h0

end

end Uniruledness.AbelianCover
