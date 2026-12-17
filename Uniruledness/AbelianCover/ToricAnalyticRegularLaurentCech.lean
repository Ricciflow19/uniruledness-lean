import Uniruledness.AbelianCover.ToricAnalyticRegularLaurent
import Uniruledness.AbelianCover.ToricRegularLaurentCechOne
import Uniruledness.AbelianCover.ToricLaurentCoefficientAdd

/-!
# Reduction of analytic toric cotangent cocycles to constant weights
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 18500000 in
/-- A regular analytic cotangent cocycle with a nonpositive H twist
has a representative supported on the constant Laurent weight.
The difference has a regular analytic vertex primitive. -/
theorem toricAnalyticRegularLaurentCech_reduce_to_zero
    (residue : Fin 6 → E →L[ℂ] ℂ) (k : ℤ) (hk : 0 ≤ k)
    (b : MaximalChart → MaximalChart → V → E)
    (hb : ∀ i j, toricAnalyticRegularLogCoefficients residue i {i, j} (b i j))
    (hClosed : ∀ i j l, EqOn (toricAnalyticNormalizeFrame (twist k) i (b i l))
      (toricAnalyticNormalizeFrame (twist k) i (b i j) + toricAnalyticNormalizeFrame (twist k) j (b j l)) torus) :
    ∃ (c : MaximalChart → MaximalChart → E) (p : MaximalChart → V → E),
      (∀ i j l, c i l = c i j + c j l) ∧
      (∀ i j, c i j ≠ 0 → ∀ a ∈ cechCommonRays {i, j}, 0 ≤ twist k a) ∧
      (∀ i j a, a ∈ cechCommonRays {i, j} → twist k a = 0 → residue a (c i j) = 0) ∧
      (∀ i, toricAnalyticRegularLogCoefficients residue i {i} (p i)) ∧
      ∀ i j z, z ∈ torus →
        toricAnalyticNormalizeFrame (twist k) i (b i j) z =
          c i j + (toricAnalyticNormalizeFrame (twist k) j (p j) z -
            toricAnalyticNormalizeFrame (twist k) i (p i) z) := by
  let F (i j : MaximalChart) := toricAnalyticNormalizeFrame (twist k) i (b i j)
  let O := toricLaurentChartExponentEquiv 0
  let B (i j : MaximalChart) (m : Ray) := toricLaurentCoefficient (F i j) (O m)
  have hF (i j : MaximalChart) : DifferentiableOn ℂ (F i j) torus :=
    toricAnalyticNormalizeFrame_differentiableOn _ _ ((hb i j).1.mono
      (fun _ hx t _ => hx t (Finset.mem_univ _)))
  have hBV (i j : MaximalChart) : ToricLaurentNormallySummable (B i j ∘ O.symm) := by
    change ToricLaurentNormallySummable (fun m => toricLaurentCoefficient (F i j) (O (O.symm m)))
    simpa only [Equiv.apply_symm_apply] using toricLaurentCoefficient_normallySummable (hF i j)
  have hBClosed (i j l : MaximalChart) (m : Ray) : B i l m = B i j m + B j l m :=
    (toricLaurentCoefficient_congr_torus (hClosed i j l) (O m)).trans
      (toricLaurentCoefficient_add (hF i j) (hF j l) (O m))
  have hBZero (i j : MaximalChart) (m : Ray) (hm : {i, j} ∈ excludedCechFaces (negativeHBadRays k m)) :
      B i j m = 0 :=
    negativeH_analyticFrameCoefficient_eq_zero k {i, j} i (by simp) (hb i j).1 m hm
  have hBRes (i j : MaximalChart) (a : Fin 6) (m : Ray) (ha : a ∈ cechCommonRays {i, j})
      (h : rayPairing a (toricLaurentExponent m) + twist k a = 0) : residue a (B i j m) = 0 :=
    toricAnalyticRegularLogCoefficients_zero_residue residue (twist k) {i, j} i (by simp) (hb i j) m a ha h
  obtain ⟨A, hA, hASupp, hARes, hStep⟩ :=
    toricRegularLaurentCechOne_exact_off_zero (fun a => (residue a).toLinearMap.toAddMonoidHom)
      O.symm k hk B hBV hBClosed hBZero hBRes
  let p := fun i => toricAnalyticLaurentFrameSection (twist k) i (A i)
  let c := fun i j => B i j ⟨0, 0, 0⟩
  have hZeroExp : toricLaurentExponent ⟨0, 0, 0⟩ = 0 := by
    funext t
    fin_cases t <;> rfl
  refine ⟨c, p, fun i j l => hBClosed i j l _, ?_, ?_, ?_, ?_⟩
  · intro i j hc a ha
    have h := toricLaurent_normalizeFrame_support (twist k) {i, j} (i := i) (by simp)
      (hb i j).1 ⟨0, 0, 0⟩ hc a ha
    simpa only [hZeroExp, map_zero, zero_add] using h
  · intro i j a ha h
    exact hBRes i j a _ ha (by simp only [hZeroExp, map_zero, zero_add, h])
  · intro i
    apply toricAnalyticRegularLogCoefficients_laurentFrameSection residue (twist k) i {i} (by simp) (hA i)
    · intro m hm a ha
      apply (negativeH_weight_nonneg_iff k m a).mpr
      intro hBad
      exact hm (hASupp i m (mem_excludedCechFaces.mpr ⟨⟨i, by simp⟩, a, hBad, mem_cechCommonRays.mp ha⟩))
    · intro m a ha h
      exact hARes i a m (mem_cechCommonRays.mp ha i (by simp)) h
  · intro i j z hz
    have hP (l : MaximalChart) : HasSum (fun m : Ray => toricLaurentMonomial z m • A l (O.symm m))
        (toricAnalyticNormalizeFrame (twist k) l (p l) z) := by
      rw [show p l = toricAnalyticLaurentFrameSection (twist k) l (A l) from rfl,
        toricAnalyticNormalizeFrame_laurentFrameSection (twist k) l (hA l) hz]
      exact ((hA l).summable_at hz).hasSum
    have hO : O ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by decide
    have hConst : HasSum (fun m : Ray => toricLaurentMonomial z m •
        (if O.symm m = ⟨0, 0, 0⟩ then B i j (O.symm m) else 0)) (c i j) := by
      have hTest (m : Ray) : O.symm m = ⟨0, 0, 0⟩ ↔ m = ⟨0, 0, 0⟩ := by
        rw [Equiv.symm_apply_eq, hO]
      have hTerm (m : Ray) : toricLaurentMonomial z m •
          (if O.symm m = ⟨0, 0, 0⟩ then B i j (O.symm m) else 0) =
            if m = ⟨0, 0, 0⟩ then c i j else 0 := by
        by_cases hm : m = ⟨0, 0, 0⟩
        · subst m
          rw [if_pos ((hTest _).mpr rfl), if_pos rfl, show O.symm ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ from (hTest _).mpr rfl]
          simp [toricLaurentMonomial, c]
        · simp [hm, hTest]
      simpa only [hTerm] using (hasSum_ite_eq (⟨0, 0, 0⟩ : Ray) (c i j))
    apply (toricLaurentExpansion_hasSum (hF i j) hz).unique
    convert hConst.add ((hP j).sub (hP i)) using 1
    ext m
    simp only [← smul_sub, ← smul_add, ← hStep i j (O.symm m)]
    change toricLaurentMonomial z m • toricLaurentCoefficient (F i j) m =
      toricLaurentMonomial z m • toricLaurentCoefficient (F i j) (O (O.symm m))
    rw [O.apply_symm_apply]

end

end Uniruledness.AbelianCover
