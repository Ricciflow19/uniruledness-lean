import Uniruledness.AbelianCover.ToricLaurentChartChange

/-!
# Equality of Laurent coefficients across analytic toric frames
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A Laurent coefficient depends only on the values on the complex torus. -/
theorem toricLaurentCoefficient_congr_torus {f g : V → E}
    (h : EqOn f g torus) (m : Ray) :
    toricLaurentCoefficient f m = toricLaurentCoefficient g m := by
  have h₂ := toricCoordinateLaurentStep_congr h 2 zero_lt_one m.z
  have h₁ := toricCoordinateLaurentStep_congr h₂ 1 zero_lt_one m.y
  have h₀ := toricCoordinateLaurentStep_congr h₁ 0 zero_lt_one m.x
  have hEmpty : ((Finset.univ : Finset (Fin 3)).erase 2 |>.erase 1 |>.erase 0) = ∅ := by decide
  exact h₀ (by simp [hEmpty, puncturedCoordinates])

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic torus functions representing the same section in two
vertex charts have the same Laurent coefficients in global weights. -/
theorem toricLaurentCoefficient_vertex_transport (i j : MaximalChart)
    {f g : V → E} (hf : DifferentiableOn ℂ f torus)
    (hAgree : ∀ x y : V, x ∈ torus → y ∈ torus →
      toricComplexVertexMap i x = toricComplexVertexMap j y → f x = g y)
    (m : Ray) :
    toricLaurentCoefficient f (toricLaurentChartExponentEquiv i m) =
      toricLaurentCoefficient g (toricLaurentChartExponentEquiv j m) := by
  let I := toricLaurentChartExponentEquiv i
  let J := toricLaurentChartExponentEquiv j
  let e := J.symm.trans I
  let a := toricLaurentCoefficient f
  let b (v : Ray) := a (e v)
  have hB : ToricLaurentNormallySummable b :=
    toricLaurentNormallySummable_vertex_change i j (toricLaurentCoefficient_normallySummable hf)
  have hFunction : EqOn g (fun y => ∑' n : Ray, toricLaurentMonomial y n • b n) torus := by
    intro y hy
    have hy₀ (k : Fin 3) : y k ≠ 0 := hy k (Finset.mem_univ _)
    let x := toricMonomialMap (toricVertexChangeExponents j i) y
    have hx : x ∈ torus := fun k _ => toricVertexMonomialChange_ne_zero j i hy₀ k
    have hxy : toricComplexVertexMap i x = toricComplexVertexMap j y :=
      toricComplexVertexMap_monomial_change j i y hy₀
    calc
      g y = f x := (hAgree x y hx hy hxy).symm
      _ = ∑' n : Ray, toricLaurentMonomial x n • a n :=
        (toricLaurentExpansion_hasSum hf hx).tsum_eq.symm
      _ = ∑' n : Ray, toricLaurentMonomial x (e n) • a (e n) :=
        (e.tsum_eq (fun n => toricLaurentMonomial x n • a n)).symm
      _ = _ := by
        apply tsum_congr
        intro n
        have h := toricLaurentMonomial_vertex_change j i y hy₀ (J.symm n)
        change toricLaurentMonomial x (e n) = toricLaurentMonomial y (J (J.symm n)) at h
        rw [J.apply_symm_apply] at h
        exact congrArg (fun s : ℂ => s • b n) h
  have h := (toricLaurentCoefficient_congr_torus hFunction (J m)).trans
    (toricLaurentCoefficient_tsum_monomial b hB (J m))
  change toricLaurentCoefficient g (J m) = a (I (J.symm (J m))) at h
  rw [J.symm_apply_apply] at h
  exact h.symm

end

end Uniruledness.AbelianCover
