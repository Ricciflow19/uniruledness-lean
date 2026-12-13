import Uniruledness.AbelianCover.ToricLaurentSeriesExtraction
import Uniruledness.AbelianCover.ToricLaurentExtension

/-!
# Uniqueness of the convergent Laurent expansion
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def removeExponent (i : Fin 3) (w : Ray) : Ray :=
  ⟨if i = 0 then 0 else w.x, if i = 1 then 0 else w.y, if i = 2 then 0 else w.z⟩

private theorem monomial_update_eq (i : Fin 3) (x : V) (z : ℂ) (w : Ray) :
    toricLaurentMonomial (Function.update x i z) w =
      z ^ toricLaurentExponent w i * toricLaurentMonomial x (removeExponent i w) := by
  fin_cases i <;> simp [Function.update, toricLaurentMonomial, toricLaurentExponent, removeExponent] <;> ring

omit [CompleteSpace E] in
private theorem toricCoordinateLaurentStep_zero (i : Fin 3) (r : ℝ) (m : ℤ) :
    toricCoordinateLaurentStep i r m (fun _ : V => (0 : E)) = 0 := by
  funext x
  simp [toricCoordinateLaurentStep, annularLaurentCoefficient, circleIntegral]

private theorem toricCoordinateLaurentStep_monomial (i : Fin 3) {r : ℝ} (hr : 0 < r)
    (v : E) (w : Ray) (m : ℤ) :
    toricCoordinateLaurentStep i r m (fun z => toricLaurentMonomial z w • v) =
      fun x => if toricLaurentExponent w i = m then toricLaurentMonomial x (removeExponent i w) • v else 0 := by
  funext x
  unfold toricCoordinateLaurentStep
  simp only [monomial_update_eq, mul_smul]
  exact annularLaurentCoefficient_monomial _ hr _ _

set_option maxHeartbeats 8900000 in
/-- The three-variable Cauchy coefficient extracts precisely the
matching toric monomial. -/
theorem toricLaurentCoefficientAtRadii_monomial (v : E) (w m : Ray) (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i) :
    toricLaurentCoefficientAtRadii (fun z => toricLaurentMonomial z w • v) r m =
      if w = m then v else 0 := by
  unfold toricLaurentCoefficientAtRadii
  have h₂Step := toricCoordinateLaurentStep_monomial 2 (hr 2) v w m.z
  change _ = (fun x => if w.z = m.z then toricLaurentMonomial x (removeExponent 2 w) • v else 0) at h₂Step
  rw [h₂Step]
  by_cases h₂ : w.z = m.z
  · simp only [ite_eq_left h₂]
    have h₁Step := toricCoordinateLaurentStep_monomial 1 (hr 1) v (removeExponent 2 w) m.y
    change _ = (fun x => if w.y = m.y then
      toricLaurentMonomial x (removeExponent 1 (removeExponent 2 w)) • v else 0) at h₁Step
    rw [h₁Step]
    by_cases h₁ : w.y = m.y
    · simp only [ite_eq_left h₁]
      have h₀Step := toricCoordinateLaurentStep_monomial 0 (hr 0) v (removeExponent 1 (removeExponent 2 w)) m.x
      change _ = (fun x => if w.x = m.x then toricLaurentMonomial x ⟨0, 0, 0⟩ • v else 0) at h₀Step
      rw [h₀Step]
      by_cases h₀ : w.x = m.x
      · have h : w = m := by cases w; cases m; simp_all
        simp [toricLaurentMonomial, h]
      · have h : w ≠ m := fun h => h₀ (congrArg Ray.x h)
        simp only [ite_eq_right h₀, ite_eq_right h]
    · have h : w ≠ m := fun h => h₁ (congrArg Ray.y h)
      simp only [ite_eq_right h₁, ite_eq_right h, toricCoordinateLaurentStep_zero, Pi.zero_apply]
  · have h : w ≠ m := fun h => h₂ (congrArg Ray.z h)
    simp only [ite_eq_right h₂, ite_eq_right h, toricCoordinateLaurentStep_zero]
    change toricCoordinateLaurentStep 0 (r 0) m.x (fun _ => (0 : E)) 0 = 0
    rw [toricCoordinateLaurentStep_zero]
    rfl

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficients of a normally convergent Laurent sum recover the
given family. In particular, monomial coordinate changes can be checked
on the convergent expansions. -/
theorem toricLaurentCoefficient_tsum_monomial (a : Ray → E)
    (hSum : ToricLaurentNormallySummable a) (m : Ray) :
    toricLaurentCoefficient (fun z => ∑' w, toricLaurentMonomial z w • a w) m = a m := by
  let _ : Countable Ray := (show Function.Injective (fun w : Ray => (w.x, w.y, w.z)) from
    fun w m h => by cases w; cases m; simpa using h).countable
  let r : Fin 3 → ℝ := fun _ => 1
  let F (w : Ray) (z : V) := toricLaurentMonomial z w • a w
  let u (w : Ray) := ‖a w‖ * toricLaurentRadiusWeight r w
  have hr (i : Fin 3) : 0 < r i := zero_lt_one
  have hu : Summable u := hSum r hr
  have hF (w : Ray) : DifferentiableOn ℂ (F w) (puncturedCoordinates Finset.univ) :=
    toricMonomialTerm_differentiableOn _ a (fun _ _ i hi => False.elim (hi (Finset.mem_univ i))) w
  have hU (w : Ray) (z : V) (hz : ∀ j, z j ∈ sphere 0 (r j)) : ‖F w z‖ ≤ u w := by
    have hp (j : Fin 3) : ‖z j‖ = r j := by
      simpa only [sub_zero] using mem_sphere_iff_norm.mp (hz j)
    apply le_of_eq
    simp only [F, norm_smul, toricLaurentMonomial, norm_mul, Complex.norm_zpow, hp, u, toricLaurentRadiusWeight]
    ring
  have h := toricLaurentCoefficientAtRadii_hasSum_of_uniform_bound hr hF hu hU m
  have hTerm (w : Ray) : toricLaurentCoefficientAtRadii (F w) r m = if w = m then a w else 0 :=
    toricLaurentCoefficientAtRadii_monomial (a w) w m r hr
  have h0 : (∑' w, toricLaurentCoefficientAtRadii (F w) r m) = a m := by
    rw [tsum_eq_single m]
    · simp [hTerm]
    · intro w hw
      simp [hTerm, hw]
  exact h.tsum_eq.symm.trans h0

end

end Uniruledness.AbelianCover
