import Uniruledness.AbelianCover.ToricCoordinateLaurentStep
import Uniruledness.AbelianCover.ToricLaurentRadiusBounds

/-!
# Laurent coefficients on the complex three-dimensional torus
-/

namespace Uniruledness.AbelianCover

open Metric Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torusDomain := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Compute a Laurent coefficient by three successive circle integrals. -/
def toricLaurentCoefficientAtRadii (f : V → E) (r : Fin 3 → ℝ) (m : Ray) : E :=
  toricCoordinateLaurentStep 0 (r 0) m.x
    (toricCoordinateLaurentStep 1 (r 1) m.y (toricCoordinateLaurentStep 2 (r 2) m.z f)) 0

private theorem reverse_erase_two : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
private theorem reverse_erase_one : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
private theorem reverse_erase_zero : ({0} : Finset (Fin 3)).erase 0 = ∅ := by decide

set_option maxHeartbeats 6200000 in
/-- The toric coefficient of a holomorphic function on the complex
torus does not depend on any of the three positive radii. -/
theorem toricLaurentCoefficientAtRadii_eq {f : V → E} (hf : DifferentiableOn ℂ f torusDomain)
    {r R : Fin 3 → ℝ} (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i) (m : Ray) :
    toricLaurentCoefficientAtRadii f r m = toricLaurentCoefficientAtRadii f R m := by
  have hInner := toricCoordinateLaurentStep_radius_eq hf 2 (hr 2) (hR 2) m.z
  rw [reverse_erase_two] at hInner
  have hInner₁ := toricCoordinateLaurentStep_congr hInner 1 (hr 1) m.y
  rw [reverse_erase_one] at hInner₁
  have hInner₂ := toricCoordinateLaurentStep_congr hInner₁ 0 (hr 0) m.x
  rw [reverse_erase_zero] at hInner₂
  have hD₂ := toricCoordinateLaurentStep_differentiableOn hf 2 (hR 2) m.z
  rw [reverse_erase_two] at hD₂
  have hMid := toricCoordinateLaurentStep_radius_eq hD₂ 1 (hr 1) (hR 1) m.y
  rw [reverse_erase_one] at hMid
  have hMid₁ := toricCoordinateLaurentStep_congr hMid 0 (hr 0) m.x
  rw [reverse_erase_zero] at hMid₁
  have hD₁ := toricCoordinateLaurentStep_differentiableOn hD₂ 1 (hR 1) m.y
  rw [reverse_erase_one] at hD₁
  have hOuter := toricCoordinateLaurentStep_radius_eq hD₁ 0 (hr 0) (hR 0) m.x
  rw [reverse_erase_zero] at hOuter
  have h0 : (0 : V) ∈ puncturedCoordinates ∅ := by simp [puncturedCoordinates]
  exact (hInner₂ h0).trans ((hMid₁ h0).trans (hOuter h0))

/-- After all three coordinates have been integrated, the resulting
coefficient is independent of the input point of the iterated projection. -/
theorem toricLaurentCoefficientAtRadii_anypoint (f : V → E) (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (m : Ray) (x : V) :
    toricCoordinateLaurentStep 0 (r 0) m.x
      (toricCoordinateLaurentStep 1 (r 1) m.y (toricCoordinateLaurentStep 2 (r 2) m.z f)) x =
        toricLaurentCoefficientAtRadii f r m := by
  unfold toricLaurentCoefficientAtRadii toricCoordinateLaurentStep
  apply annularLaurentCoefficient_congr (hr 0)
  intro z₀ _
  apply annularLaurentCoefficient_congr (hr 1)
  intro z₁ _
  apply annularLaurentCoefficient_congr (hr 2)
  intro z₂ _
  apply congrArg f
  funext j
  fin_cases j <;> simp [Function.update]

/-- The coefficients given by using the unit circle in each complex
torus coordinate. -/
def toricLaurentCoefficient (f : V → E) (m : Ray) : E :=
  toricLaurentCoefficientAtRadii f (fun _ => 1) m

private theorem norm_eq_of_sphere {z : ℂ} {r : ℝ} (hz : z ∈ sphere 0 r) : ‖z‖ = r :=
  by simpa only [sub_zero] using mem_sphere_iff_norm.mp hz

set_option maxHeartbeats 6800000 in
/-- A bound on the function on a coordinate polytorus bounds all of its
iterated Cauchy Laurent coefficients at that polyradius. -/
theorem toricLaurentCoefficientAtRadii_norm_le {f : V → E} {r : Fin 3 → ℝ}
    (hr : ∀ i, 0 < r i) {M : ℝ} (hM : ∀ x : V, (∀ j, x j ∈ sphere 0 (r j)) → ‖f x‖ ≤ M)
    (m : Ray) :
    ‖toricLaurentCoefficientAtRadii f r m‖ * toricLaurentRadiusWeight r m ≤ M := by
  let f₂ := toricCoordinateLaurentStep 2 (r 2) m.z f
  let f₁ := toricCoordinateLaurentStep 1 (r 1) m.y f₂
  have h₂ (x : V) (hx : x 0 ∈ sphere 0 (r 0)) (hy : x 1 ∈ sphere 0 (r 1)) :
      ‖f₂ x‖ ≤ M * r 2 ^ (-m.z) := by
    apply annularLaurentCoefficient_norm_le (hr 2)
    intro z hz
    apply hM
    intro j
    fin_cases j
    · simpa [Function.update] using hx
    · simpa [Function.update] using hy
    · simpa [Function.update] using hz
  have h₁ (x : V) (hx : x 0 ∈ sphere 0 (r 0)) :
      ‖f₁ x‖ ≤ (M * r 2 ^ (-m.z)) * r 1 ^ (-m.y) := by
    apply annularLaurentCoefficient_norm_le (hr 1)
    intro z hz
    exact h₂ _ (by simpa [Function.update] using hx) (by simpa [Function.update] using hz)
  have h₀ : ‖toricLaurentCoefficientAtRadii f r m‖ ≤
      ((M * r 2 ^ (-m.z)) * r 1 ^ (-m.y)) * r 0 ^ (-m.x) := by
    apply annularLaurentCoefficient_norm_le (hr 0)
    intro z hz
    exact h₁ (Function.update 0 0 z) (by simpa [Function.update] using hz)
  have hWeight : 0 ≤ toricLaurentRadiusWeight r m :=
    mul_nonneg (mul_nonneg (zpow_nonneg (hr 0).le _) (zpow_nonneg (hr 1).le _)) (zpow_nonneg (hr 2).le _)
  refine (mul_le_mul_of_nonneg_right h₀ hWeight).trans_eq ?_
  unfold toricLaurentRadiusWeight
  simp only [zpow_neg]
  field_simp [zpow_ne_zero _ (hr 0).ne', zpow_ne_zero _ (hr 1).ne', zpow_ne_zero _ (hr 2).ne']

set_option maxHeartbeats 6600000 in
/-- The toric Laurent coefficients of a holomorphic function on the
complex torus are absolutely summable on every coordinate polytorus. -/
theorem toricLaurentCoefficient_normallySummable {f : V → E}
    (hf : DifferentiableOn ℂ f torusDomain) :
    ToricLaurentNormallySummable (toricLaurentCoefficient f) := by
  apply toricLaurentNormallySummable_of_radius_bound
  intro r hr
  let T := (univ : Set (Fin 3)).pi (fun j => sphere (0 : ℂ) (r j))
  have hT : IsCompact T := isCompact_univ_pi (fun j => isCompact_sphere 0 (r j))
  have hSub : T ⊆ torusDomain := by
    intro z hz i _
    have he := norm_eq_of_sphere (hz i (mem_univ i))
    exact norm_pos_iff.mp (he ▸ hr i)
  obtain ⟨M, hM⟩ := hT.bddAbove_image (hf.continuousOn.mono hSub).norm
  refine ⟨M, fun m => ?_⟩
  rw [toricLaurentCoefficient, toricLaurentCoefficientAtRadii_eq hf (fun _ => zero_lt_one) hr]
  exact toricLaurentCoefficientAtRadii_norm_le hr (fun x hx => hM ⟨x, fun j _ => hx j, rfl⟩) m

end

end Uniruledness.AbelianCover
