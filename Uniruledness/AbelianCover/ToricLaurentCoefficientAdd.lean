import Uniruledness.AbelianCover.ToricLaurentAnalyticTransport

/-!
# Linearity of Laurent extraction on holomorphic torus functions
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E]

/-- Finite sums preserve normal convergence of Laurent coefficients. -/
theorem ToricLaurentNormallySummable.add {a b : Ray → E}
    (ha : ToricLaurentNormallySummable a) (hb : ToricLaurentNormallySummable b) :
    ToricLaurentNormallySummable (a + b) := by
  intro r hr
  refine ((ha r hr).add (hb r hr)).of_nonneg_of_le ?_ ?_
  · intro m
    exact mul_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg (zpow_nonneg (hr 0).le _) (zpow_nonneg (hr 1).le _)) (zpow_nonneg (hr 2).le _))
  · intro m
    change ‖a m + b m‖ * toricLaurentRadiusWeight r m ≤
      ‖a m‖ * toricLaurentRadiusWeight r m + ‖b m‖ * toricLaurentRadiusWeight r m
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (mul_nonneg
      (mul_nonneg (zpow_nonneg (hr 0).le _) (zpow_nonneg (hr 1).le _)) (zpow_nonneg (hr 2).le _))

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- The Laurent coefficients of a sum of holomorphic functions are the
sums of their Laurent coefficients. -/
theorem toricLaurentCoefficient_add {f g : V → E}
    (hf : DifferentiableOn ℂ f torus) (hg : DifferentiableOn ℂ g torus) (m : Ray) :
    toricLaurentCoefficient (f + g) m = toricLaurentCoefficient f m + toricLaurentCoefficient g m := by
  let a := toricLaurentCoefficient f + toricLaurentCoefficient g
  have hA : ToricLaurentNormallySummable a :=
    (toricLaurentCoefficient_normallySummable hf).add (toricLaurentCoefficient_normallySummable hg)
  have hEq : EqOn (f + g) (fun z => ∑' n : Ray, toricLaurentMonomial z n • a n) torus := by
    intro z hz
    have h := (toricLaurentExpansion_hasSum hf hz).add (toricLaurentExpansion_hasSum hg hz)
    have ht : HasSum (fun n : Ray => toricLaurentMonomial z n • a n) (f z + g z) := by
      simpa only [a, Pi.add_apply, smul_add] using h
    exact ht.tsum_eq.symm
  exact (toricLaurentCoefficient_congr_torus hEq m).trans (toricLaurentCoefficient_tsum_monomial a hA m)

/-- Laurent extraction commutes with subtraction. -/
theorem toricLaurentCoefficient_sub {f g : V → E}
    (hf : DifferentiableOn ℂ f torus) (hg : DifferentiableOn ℂ g torus) (m : Ray) :
    toricLaurentCoefficient (f - g) m = toricLaurentCoefficient f m - toricLaurentCoefficient g m := by
  have hEq : EqOn ((f - g) + g) f torus := fun z _ => sub_add_cancel (f z) (g z)
  have h := (toricLaurentCoefficient_add (hf.sub hg) hg m).symm.trans
    (toricLaurentCoefficient_congr_torus hEq m)
  exact eq_sub_of_add_eq h

end

end Uniruledness.AbelianCover
