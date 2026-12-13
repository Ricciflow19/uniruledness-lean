import Uniruledness.AbelianCover.ToricAnalyticBranchFrame
import Uniruledness.AbelianCover.NegativeHAnalyticCechZero
import Uniruledness.AbelianCover.NegativeHAnalyticCechOne
import Uniruledness.AbelianCover.NegativeHAnalyticCechTwo

/-!
# Negative Čech exactness for the analytic branch residues
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩
private abbrev normalize (k : ℤ) := toricAnalyticNormalizeFrame (E := ℂ) (twist k)
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

private theorem twist_succ_add_branch (k : ℤ) :
    twist (k + 1) + boundaryDivisor 5 = twist k := by
  funext j
  fin_cases j <;> norm_num [liftCoordinates, boundaryDivisor, Pi.add_apply]

private theorem normalize_branch_mul (b : Fin 4) (k : ℤ) (i : MaximalChart) (g : V → ℂ)
    (z : V) (hz : z ∈ torus) :
    normalize k i (toricAnalyticBranchCoefficient b i * g) z =
      toricAnalyticBranchCommonFrame b z * normalize (k + 1) i g z := by
  have hAdd : boundaryDivisor 5 + twist (k + 1) = twist k := by
    rw [add_comm, twist_succ_add_branch]
  change toricAnalyticNormalizeFrame (twist k) i _ z = _
  rw [← hAdd, toricAnalyticNormalizeFrame_mul _ _ _ _ _ _ hz,
    toricAnalyticNormalizeFrame_branchCoefficient _ _ _ hz]

set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A negatively twisted holomorphic cochain whose coboundary vanishes along
an actual branch is a coboundary along that branch. -/
theorem hBranchNegativeAnalyticResidueCech_exact_one_of_lifts
    (b : Fin 4) (k : ℤ) (hk : 0 < k)
    (a : MaximalChart → MaximalChart → V → ℂ)
    (ha : ∀ i j, DifferentiableOn ℂ (a i j) (overlap i {i, j}))
    (hClosed : ∀ i j l x, x ∈ overlap i {i, j, l} → toricAnalyticBranchCoefficient b i x = 0 →
      toricAnalyticFrameCechDOne (twist k) a i j l x = 0) :
    ∃ f : MaximalChart → V → ℂ, (∀ i, Differentiable ℂ (f i)) ∧
      ∀ i j x, x ∈ overlap i {i, j} → toricAnalyticBranchCoefficient b i x = 0 →
        a i j x = toricAnalyticFrameCechDZero (twist k) f i j x := by
  let β := toricAnalyticBranchCoefficient b
  let B := toricAnalyticBranchCommonFrame b
  have hDiv (i j l : MaximalChart) :
      ∃ q : V → ℂ, DifferentiableOn ℂ q (overlap i {i, j, l}) ∧
        EqOn (toricAnalyticFrameCechDOne (twist k) a i j l) (β i * q) (overlap i {i, j, l}) :=
    hBranchPolynomialSection_holomorphic_division i b (isOpen_puncturedCoordinates _)
      (toricAnalyticFrameCechDOne_differentiableOn (twist k) a ha i j l) (hClosed i j l)
  choose q hq hDivEq using hDiv
  have hTorus (i : MaximalChart) (J : Finset MaximalChart) : torus ⊆ overlap i J :=
    fun _ hz t _ => hz t (Finset.mem_univ t)
  have hDivCommon (i j l : MaximalChart) (z : V) (hz : z ∈ torus) :
      normalize k j (a j l) z - normalize k i (a i l) z + normalize k i (a i j) z =
        B z * normalize (k + 1) i (q i j l) z := by
    rw [← toricAnalyticNormalizeFrame_cechDOne _ _ _ _ _ _ hz, ← normalize_branch_mul b k i _ _ hz]
    let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
    let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter (twist k) i))
    have hx : x ∈ overlap i {i, j, l} := fun t _ =>
      toricVertexMonomialChange_ne_zero 0 i (fun u => hz u (Finset.mem_univ _)) t
    exact congrArg (fun u : ℂ => toricLaurentMonomial x m • u) (hDivEq i j l hx)
  have hQ (i j l v : MaximalChart) (z : V) (hz : z ∈ torus) :
      normalize (k + 1) j (q j l v) z - normalize (k + 1) i (q i l v) z +
        normalize (k + 1) i (q i j v) z - normalize (k + 1) i (q i j l) z = 0 := by
    let Q := fun (i j l : MaximalChart) => normalize (k + 1) i (q i j l)
    have hDiff (i j l : MaximalChart) : DifferentiableOn ℂ (Q i j l) torus :=
      toricAnalyticNormalizeFrame_differentiableOn _ _ ((hq i j l).mono (hTorus i _))
    let F := Q j l v - Q i l v + Q i j v - Q i j l
    have hF : DifferentiableOn ℂ F torus :=
      (((hDiff j l v).sub (hDiff i l v)).add (hDiff i j v)).sub (hDiff i j l)
    apply continuousOn_eqOn_of_dense (toricAnalyticBranchCommonFrame_nonzero_dense b)
      (isOpen_puncturedCoordinates _) hF.continuousOn continuousOn_const _ hz
    intro y hy
    have hB : B y ≠ 0 := hy.2
    apply mul_left_cancel₀ hB
    change B y * (Q j l v y - Q i l v y + Q i j v y - Q i j l y) = B y * 0
    simp only [mul_sub, mul_add, mul_zero, Q, ← hDivCommon _ _ _ _ hy.1]
    ring
  obtain ⟨p, hp, hPEq⟩ := negativeH_analyticCechTwo_exact_on_commonTorus (k + 1) (by omega) q hq hQ
  let a' := fun i j => a i j - β i * p i j
  have ha' (i j : MaximalChart) : DifferentiableOn ℂ (a' i j) (overlap i {i, j}) :=
    (ha i j).sub ((toricAnalyticBranchCoefficient_differentiable b i).differentiableOn.mul (hp i j))
  have hClosed' (i j l : MaximalChart) (z : V) (hz : z ∈ torus) :
      normalize k i (a' i l) z = normalize k i (a' i j) z + normalize k j (a' j l) z := by
    change normalize k i (_ - β i * _) z = normalize k i (_ - β i * _) z + normalize k j (_ - β j * _) z
    simp only [toricAnalyticNormalizeFrame_sub, β, normalize_branch_mul _ _ _ _ _ hz]
    have he := hDivCommon i j l z hz
    have hpz := hPEq i j l z hz
    change normalize (k + 1) i (q i j l) z = normalize (k + 1) j (p j l) z -
      normalize (k + 1) i (p i l) z + normalize (k + 1) i (p i j) z at hpz
    rw [hpz] at he
    simp only [B, mul_add, mul_sub] at he
    linear_combination -he
  obtain ⟨f, hf, hFEq⟩ := negativeH_analyticCechOne_exact_on_commonTorus k hk a' ha' hClosed'
  have hExact (i j : MaximalChart) :
      EqOn (a' i j) (toricAnalyticFrameCechDZero (twist k) f i j) (overlap i {i, j}) := by
    apply toricAnalyticFrame_eqOn_of_normalize_eq (twist k) i {i, j} (ha' i j)
      (toricAnalyticFrameCechDZero_differentiableOn _ _ hf i j)
    intro z hz
    rw [toricAnalyticNormalizeFrame_cechDZero _ _ _ _ _ hz]
    exact hFEq i j z hz
  refine ⟨f, hf, fun i j x hx hβ => ?_⟩
  have he := hExact i j hx
  change a i j x - β i x * p i j x = _ at he
  simpa [β, hβ] using he

set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A negatively twisted holomorphic zero-cochain that glues along an
actual branch vanishes there. -/
theorem hBranchNegativeAnalyticResidueCech_zero_of_lifts
    (b : Fin 4) (k : ℤ) (hk : 0 < k)
    (f : MaximalChart → V → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hClosed : ∀ i j x, x ∈ overlap i {i, j} → toricAnalyticBranchCoefficient b i x = 0 →
      toricAnalyticFrameCechDZero (twist k) f i j x = 0) :
    ∀ i x, toricAnalyticBranchCoefficient b i x = 0 → f i x = 0 := by
  let β := toricAnalyticBranchCoefficient b
  let B := toricAnalyticBranchCommonFrame b
  have hDiv (i j : MaximalChart) :
      ∃ q : V → ℂ, DifferentiableOn ℂ q (overlap i {i, j}) ∧
        EqOn (toricAnalyticFrameCechDZero (twist k) f i j) (β i * q) (overlap i {i, j}) :=
    hBranchPolynomialSection_holomorphic_division i b (isOpen_puncturedCoordinates _)
      (toricAnalyticFrameCechDZero_differentiableOn (twist k) f hf i j) (hClosed i j)
  choose q hq hDivEq using hDiv
  have hDivCommon (i j : MaximalChart) (z : V) (hz : z ∈ torus) :
      normalize k j (f j) z - normalize k i (f i) z =
        B z * normalize (k + 1) i (q i j) z := by
    rw [← toricAnalyticNormalizeFrame_cechDZero _ _ _ _ _ hz, ← normalize_branch_mul b k i _ _ hz]
    let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
    let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter (twist k) i))
    have hx : x ∈ overlap i {i, j} := fun t _ =>
      toricVertexMonomialChange_ne_zero 0 i (fun u => hz u (Finset.mem_univ _)) t
    exact congrArg (fun u : ℂ => toricLaurentMonomial x m • u) (hDivEq i j hx)
  have hQ (i j l : MaximalChart) (z : V) (hz : z ∈ torus) :
      normalize (k + 1) i (q i l) z = normalize (k + 1) i (q i j) z + normalize (k + 1) j (q j l) z := by
    let Q := fun i j => normalize (k + 1) i (q i j)
    have hDiff (i j : MaximalChart) : DifferentiableOn ℂ (Q i j) torus :=
      toricAnalyticNormalizeFrame_differentiableOn _ _ ((hq i j).mono (fun _ hx t _ => hx t (Finset.mem_univ _)))
    apply continuousOn_eqOn_of_dense (toricAnalyticBranchCommonFrame_nonzero_dense b)
      (isOpen_puncturedCoordinates _) (hDiff i l).continuousOn
      ((hDiff i j).add (hDiff j l)).continuousOn _ hz
    intro y hy
    have hB : B y ≠ 0 := hy.2
    apply mul_left_cancel₀ hB
    change B y * Q i l y = B y * (Q i j y + Q j l y)
    simp only [mul_add, Q, ← hDivCommon _ _ _ hy.1]
    ring
  obtain ⟨u, hu, hU⟩ := negativeH_analyticCechOne_exact_on_commonTorus (k + 1) (by omega) q hq hQ
  let f' := fun i => f i - β i * u i
  have hf' (i : MaximalChart) : Differentiable ℂ (f' i) :=
    (hf i).sub ((toricAnalyticBranchCoefficient_differentiable b i).mul (hu i))
  have hGlue (i j : MaximalChart) : EqOn (normalize k i (f' i)) (normalize k j (f' j)) torus := by
    intro z hz
    change normalize k i (_ - β i * _) z = normalize k j (_ - β j * _) z
    simp only [toricAnalyticNormalizeFrame_sub, β, normalize_branch_mul _ _ _ _ _ hz]
    have he := hDivCommon i j z hz
    have huz := hU i j z hz
    change normalize (k + 1) i (q i j) z = normalize (k + 1) j (u j) z -
      normalize (k + 1) i (u i) z at huz
    rw [huz] at he
    simp only [B, mul_sub] at he
    linear_combination -he
  have hZero := negativeH_analyticCechZero_eq_zero_on_vertices k hk f' hf' hGlue
  intro i x hx
  have he := congrFun (hZero i) x
  change f i x - β i x * u i x = 0 at he
  simpa [β, hx] using he

end

end Uniruledness.AbelianCover
