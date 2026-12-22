import Uniruledness.AbelianCover.NegativeHAnalyticFrameLaurent
import Uniruledness.AbelianCover.ToricLaurentCoefficientAdd
import Uniruledness.AbelianCover.ToricSummableLaurentCechTwo

/-!
# Analytic degree-two exactness of negative toric line twists
-/

namespace Uniruledness.AbelianCover

open Complex Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev normalize (k : ℤ) := toricAnalyticNormalizeFrame (E := ℂ) (liftCoordinates ⟨0, 0, -k⟩)

set_option maxHeartbeats 15200000 in
set_option backward.isDefEq.respectTransparency false in
/-- An analytic degree-two Čech cocycle of a negative toric twist
admits holomorphic overlap primitives. Both identities are written
in the common frame on the dense torus. -/
theorem negativeH_analyticCechTwo_exact_on_commonTorus (k : ℤ) (hk : 0 < k)
    (b : MaximalChart → MaximalChart → MaximalChart → V → ℂ)
    (hDiff : ∀ i j l, DifferentiableOn ℂ (b i j l)
      (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j, l})))
    (hCocycle : ∀ i j l v z, z ∈ torus →
      normalize k j (b j l v) z - normalize k i (b i l v) z +
        normalize k i (b i j v) z - normalize k i (b i j l) z = 0) :
    ∃ a : MaximalChart → MaximalChart → V → ℂ,
      (∀ i j, DifferentiableOn ℂ (a i j)
        (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j}))) ∧
      ∀ i j l z, z ∈ torus →
        normalize k i (b i j l) z = normalize k j (a j l) z -
          normalize k i (a i l) z + normalize k i (a i j) z := by
  let O := toricLaurentChartExponentEquiv 0
  let F (i j l : MaximalChart) := normalize k i (b i j l)
  let B (i j l : MaximalChart) (m : Ray) := toricLaurentCoefficient (F i j l) (O m)
  have hF (i j l : MaximalChart) : DifferentiableOn ℂ (F i j l) torus :=
    toricAnalyticNormalizeFrame_differentiableOn _ i ((hDiff i j l).mono
      (fun _ hx p _ => hx p (Finset.mem_univ _)))
  have hBV (i j l : MaximalChart) : ToricLaurentNormallySummable (B i j l ∘ O.symm) := by
    change ToricLaurentNormallySummable
      (fun m => toricLaurentCoefficient (F i j l) (O (O.symm m)))
    simpa only [Equiv.apply_symm_apply] using toricLaurentCoefficient_normallySummable (hF i j l)
  have hBC (i j l v : MaximalChart) (m : Ray) :
      B j l v m - B i l v m + B i j v m - B i j l m = 0 := by
    have hc : EqOn (F j l v - F i l v + F i j v) (F i j l) torus :=
      fun z hz => sub_eq_zero.mp (hCocycle i j l v z hz)
    have h := toricLaurentCoefficient_congr_torus hc (O m)
    rw [toricLaurentCoefficient_add ((hF j l v).sub (hF i l v)) (hF i j v),
      toricLaurentCoefficient_sub (hF j l v) (hF i l v)] at h
    exact sub_eq_zero.mpr h
  obtain ⟨A, hA, hAZ, hAC⟩ := negativeH_toricSummableLaurentCechTwo_exact_reindex O.symm k hk B hBV hBC
    (fun i j l m h => negativeH_analyticFrameCoefficient_eq_zero k {i, j, l} i (by simp) (hDiff i j l) m h)
  let a (i j : MaximalChart) := toricAnalyticLaurentFrameSection (E := ℂ) (liftCoordinates ⟨0, 0, -k⟩) i (A i j)
  refine ⟨a, fun i j => negativeH_analyticLaurentFrameSection_differentiableOn
    k {i, j} i (by simp) (hA i j) (hAZ i j), ?_⟩
  intro i j l z hz
  have hS (x y : MaximalChart) :
      HasSum (fun m : Ray => toricLaurentMonomial z m • A x y (O.symm m)) (normalize k x (a x y) z) := by
    have h := (hA x y).summable_at hz
    rw [show normalize k x (a x y) z =
      ∑' m : Ray, toricLaurentMonomial z m • A x y (O.symm m) from
        toricAnalyticNormalizeFrame_laurentFrameSection _ x (hA x y) hz]
    exact h.hasSum
  refine (toricLaurentExpansion_hasSum (hF i j l) hz).unique ?_
  have hs := ((hS j l).sub (hS i l)).add (hS i j)
  convert hs using 1
  ext m
  simp only [← smul_add, ← smul_sub, ← hAC i j l (O.symm m)]
  change toricLaurentMonomial z m • toricLaurentCoefficient (F i j l) m =
    toricLaurentMonomial z m • toricLaurentCoefficient (F i j l) (O (O.symm m))
  rw [O.apply_symm_apply]

end

end Uniruledness.AbelianCover
