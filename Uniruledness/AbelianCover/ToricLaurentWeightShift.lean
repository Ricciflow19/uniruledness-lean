import Uniruledness.AbelianCover.ToricLaurentAnalyticTransport

/-!
# Shifting Laurent weights by a character
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

/-- Translation of coefficient indices by a fixed character. -/
def toricLaurentWeightTranslation (d : Character) : Ray ≃ Ray where
  toFun m := toricLaurentExponentEquiv.symm (toricLaurentExponentEquiv m + d)
  invFun m := toricLaurentExponentEquiv.symm (toricLaurentExponentEquiv m - d)
  left_inv m := by simp
  right_inv m := by simp

private theorem character_translate_prod {G : Type*} [CommGroupWithZero G]
    (d : Character) (m : Ray) (z : Fin 3 → G) (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin 3, z i ^ toricLaurentExponentEquiv (toricLaurentWeightTranslation d m) i) =
      (∏ i : Fin 3, z i ^ toricLaurentExponentEquiv m i) * ∏ i : Fin 3, z i ^ d i := by
  have h : toricLaurentExponentEquiv (toricLaurentWeightTranslation d m) =
      toricLaurentExponentEquiv m + d := toricLaurentExponentEquiv.apply_symm_apply _
  rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.add_apply, zpow_add₀ (hz i)]

/-- Multiplication by the value of the shift character translates a
Laurent monomial weight. -/
theorem toricLaurentMonomial_translate (d : Character) (m : Ray) (z : V) (hz : ∀ i, z i ≠ 0) :
    toricLaurentMonomial z (toricLaurentWeightTranslation d m) =
      toricLaurentMonomial z m * toricLaurentMonomial z (toricLaurentExponentEquiv.symm d) := by
  have h (m : Ray) : toricLaurentMonomial z m = ∏ i : Fin 3, z i ^ toricLaurentExponentEquiv m i := by
    rw [Fin.prod_univ_three]
    rfl
  rw [h, h, h, toricLaurentExponentEquiv.apply_symm_apply]
  exact character_translate_prod d m z hz

theorem toricLaurentRadiusWeight_translate (d : Character) (m : Ray) (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i) :
    toricLaurentRadiusWeight r (toricLaurentWeightTranslation d m) =
      toricLaurentRadiusWeight r m * toricLaurentRadiusWeight r (toricLaurentExponentEquiv.symm d) := by
  have h (m : Ray) : toricLaurentRadiusWeight r m = ∏ i : Fin 3, r i ^ toricLaurentExponentEquiv m i := by
    rw [Fin.prod_univ_three]
    rfl
  rw [h, h, h, toricLaurentExponentEquiv.apply_symm_apply]
  exact character_translate_prod d m r (fun i => (hr i).ne')

variable {E : Type*} [NormedAddCommGroup E]

/-- Translating a Laurent family by a fixed integer weight preserves normal summability. -/
theorem toricLaurentNormallySummable_translate {a : Ray → E} (ha : ToricLaurentNormallySummable a)
    (d : Character) : ToricLaurentNormallySummable (a ∘ (toricLaurentWeightTranslation d).symm) := by
  intro r hr
  let e := toricLaurentWeightTranslation d
  let c := toricLaurentRadiusWeight r (toricLaurentExponentEquiv.symm d)
  have h := (e.symm.summable_iff).mpr ((ha r hr).mul_right c)
  change Summable (fun m : Ray => ‖a (e.symm m)‖ * toricLaurentRadiusWeight r (e.symm m) * c) at h
  have hW (m : Ray) : toricLaurentRadiusWeight r (e.symm m) * c = toricLaurentRadiusWeight r m := by
    rw [← toricLaurentRadiusWeight_translate d (e.symm m) r hr, e.apply_symm_apply]
  simpa only [Function.comp_def, mul_assoc, hW, e] using h

variable [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 10800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a Laurent expansion, multiplying by a torus monomial shifts the
coefficient indices by that character. -/
theorem toricLaurentCoefficient_smul_translate {f : V → E} (hf : DifferentiableOn ℂ f torus)
    (d : Character) (m : Ray) :
    toricLaurentCoefficient (fun z => toricLaurentMonomial z (toricLaurentExponentEquiv.symm d) • f z)
      (toricLaurentWeightTranslation d m) = toricLaurentCoefficient f m := by
  let a := toricLaurentCoefficient f
  let e := toricLaurentWeightTranslation d
  let b := a ∘ e.symm
  have hB : ToricLaurentNormallySummable b :=
    toricLaurentNormallySummable_translate (toricLaurentCoefficient_normallySummable hf) d
  have hEq : EqOn (fun z => toricLaurentMonomial z (toricLaurentExponentEquiv.symm d) • f z)
      (fun z => ∑' n : Ray, toricLaurentMonomial z n • b n) torus := by
    intro z hz
    have hz₀ (i : Fin 3) : z i ≠ 0 := hz i (Finset.mem_univ _)
    let c := toricLaurentMonomial z (toricLaurentExponentEquiv.symm d)
    have hF := (toricLaurentExpansion_hasSum hf hz).const_smul c
    change HasSum (fun n : Ray => c • (toricLaurentMonomial z n • a n)) (c • f z) at hF
    change c • f z = ∑' n : Ray, toricLaurentMonomial z n • b n
    rw [← hF.tsum_eq, ← e.tsum_eq (fun n : Ray => toricLaurentMonomial z n • b n)]
    apply tsum_congr
    intro n
    change c • (toricLaurentMonomial z n • a n) = toricLaurentMonomial z (e n) • a (e.symm (e n))
    rw [e.symm_apply_apply, toricLaurentMonomial_translate d n z hz₀, smul_smul, mul_comm c]
  have h := (toricLaurentCoefficient_congr_torus hEq (e m)).trans
    (toricLaurentCoefficient_tsum_monomial b hB (e m))
  change _ = a (e.symm (e m)) at h
  rw [e.symm_apply_apply] at h
  exact h

end

end Uniruledness.AbelianCover
