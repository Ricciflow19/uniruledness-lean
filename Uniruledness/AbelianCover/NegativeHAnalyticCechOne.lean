import Uniruledness.AbelianCover.NegativeHAnalyticFrameLaurent
import Uniruledness.AbelianCover.ToricLaurentCoefficientAdd

/-!
# Analytic degree-one exactness of negative toric line twists
-/

namespace Uniruledness.AbelianCover

open Complex Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 15200000 in
set_option backward.isDefEq.respectTransparency false in
/-- An analytic Čech edge cocycle for the negative toric twist
`-kH`, written in the local Cartier frames, has entire primitives on
the vertex charts. The coboundary identity holds in the common torus
frame, where all edge restrictions are compared. -/
theorem negativeH_analyticCechOne_exact_on_commonTorus (k : ℤ) (hk : 0 < k)
    (b : MaximalChart → MaximalChart → V → E)
    (hDiff : ∀ i j, DifferentiableOn ℂ (b i j)
      (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j})))
    (hCocycle : ∀ i j l z, z ∈ torus →
      toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i (b i l) z =
        toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i (b i j) z +
        toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) j (b j l) z) :
    ∃ a : MaximalChart → V → E,
      (∀ i, Differentiable ℂ (a i)) ∧
      ∀ i j z, z ∈ torus →
        toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i (b i j) z =
          toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) j (a j) z -
          toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i (a i) z := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let O := toricLaurentChartExponentEquiv 0
  let F (i j : MaximalChart) := toricAnalyticNormalizeFrame d i (b i j)
  let B (i j : MaximalChart) (m : Ray) := toricLaurentCoefficient (F i j) (O m)
  have hF (i j : MaximalChart) : DifferentiableOn ℂ (F i j) torus :=
    toricAnalyticNormalizeFrame_differentiableOn d i ((hDiff i j).mono
      (fun _ hx l _ => hx l (Finset.mem_univ _)))
  have hBV (i j : MaximalChart) : ToricLaurentNormallySummable (B i j ∘ O.symm) := by
    have h := toricLaurentCoefficient_normallySummable (hF i j)
    change ToricLaurentNormallySummable (fun m => toricLaurentCoefficient (F i j) (O (O.symm m)))
    simpa only [Equiv.apply_symm_apply] using h
  have hBC (i j l : MaximalChart) (m : Ray) : B i l m = B i j m + B j l m :=
    (toricLaurentCoefficient_congr_torus
      (f := F i l) (g := F i j + F j l) (fun z hz => hCocycle i j l z hz) (O m)).trans
        (toricLaurentCoefficient_add (hF i j) (hF j l) (O m))
  have hBZ (i j : MaximalChart) (m : Ray)
      (hEx : {i, j} ∈ excludedCechFaces (negativeHBadRays k m)) : B i j m = 0 := by
    exact negativeH_analyticFrameCoefficient_eq_zero k {i, j} i (by simp) (hDiff i j) m hEx
  obtain ⟨A, hA, hAZ, hAC⟩ := negativeH_toricSummableLaurentCechOne_exact_reindex
    O.symm k hk B hBV hBC hBZ
  let a (i : MaximalChart) := toricAnalyticLaurentFrameSection d i (A i)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hD := negativeH_analyticLaurentFrameSection_differentiableOn k {i} i (by simp) (hA i) (hAZ i)
    have hP : toricCechPuncturedCoordinates i {i} = ∅ := by
      ext j
      have hj : chartFacet i j ∈ chartFacets i := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      simp [toricCechPuncturedCoordinates, hj]
    apply differentiableOn_univ.mp
    simpa [a, hP, puncturedCoordinates] using hD
  · intro i j z hz
    change F i j z = toricAnalyticNormalizeFrame d j (a j) z - toricAnalyticNormalizeFrame d i (a i) z
    rw [show a j = toricAnalyticLaurentFrameSection d j (A j) from rfl,
      show a i = toricAnalyticLaurentFrameSection d i (A i) from rfl,
      toricAnalyticNormalizeFrame_laurentFrameSection d j (hA j) hz,
      toricAnalyticNormalizeFrame_laurentFrameSection d i (hA i) hz]
    change F i j z =
      (∑' m : Ray, toricLaurentMonomial z m • (A j ∘ O.symm) m) -
        ∑' m : Ray, toricLaurentMonomial z m • (A i ∘ O.symm) m
    rw [← ((hA j).summable_at hz).tsum_sub ((hA i).summable_at hz),
      ← (toricLaurentExpansion_hasSum (hF i j) hz).tsum_eq]
    apply tsum_congr
    intro m
    simp only [Function.comp_apply]
    rw [← smul_sub, ← hAC i j (O.symm m)]
    change toricLaurentMonomial z m • toricLaurentCoefficient (F i j) m =
      toricLaurentMonomial z m • toricLaurentCoefficient (F i j) (O (O.symm m))
    rw [O.apply_symm_apply]

end

end Uniruledness.AbelianCover
