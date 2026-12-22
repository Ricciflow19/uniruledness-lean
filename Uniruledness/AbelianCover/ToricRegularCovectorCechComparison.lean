import Uniruledness.AbelianCover.ToricAnalyticRegularCovectorReconstruction
import Uniruledness.AbelianCover.ToricAnalyticCotangentLaurentComparison
import Uniruledness.AbelianCover.ToricAnalyticCovectorCocycle

/-!
# Algebraic representatives of regular analytic covector cocycles
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩

theorem toricAnalyticCovectorLogVector_add (i : MaximalChart) (x : V) (p q : Ω) :
    toricAnalyticCovectorLogVector i x (p + q) =
      toricAnalyticCovectorLogVector i x p + toricAnalyticCovectorLogVector i x q := by
  unfold toricAnalyticCovectorLogVector toricAnalyticLogCoordinates
  simp only [add_apply, mul_add, add_smul, Finset.sum_add_distrib]

set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cocycle of ordinary analytic covectors has an algebraic
representative and ordinary holomorphic vertex primitives. -/
theorem toricRegularCovectorCech_exists_algebraic
    (k : ℤ) (hk : 0 ≤ k) (v : MaximalChart → MaximalChart → V → Ω)
    (hv : ∀ i j, DifferentiableOn ℂ (v i j) (overlap i {i, j}))
    (hClosed : ∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist k) v i j l) 0 (overlap i {i, j, l})) :
    ∃ (ω : ToricCotangentCechOne ℂ) (c : MaximalChart → MaximalChart → V) (p : MaximalChart → V → Ω),
      toricRegularCotangentCechDOne ℂ (twist k) ω = 0 ∧
      (∀ i j t, sectionOnTorus ℂ (twist k) i (cechCommonRays {i, j})
        (toricRegularCotangentFrameOne ℂ ω t i j) = AddMonoidAlgebra.single 0 (c i j t)) ∧
      (∀ i, Differentiable ℂ (p i)) ∧
      ∀ i j z, z ∈ torus →
        toricAnalyticNormalizeFrame (twist k) i (fun x => toricAnalyticCovectorLogVector i x (v i j x)) z =
          c i j + (toricAnalyticNormalizeFrame (twist k) j (fun x => toricAnalyticCovectorLogVector j x (p j x)) z -
            toricAnalyticNormalizeFrame (twist k) i (fun x => toricAnalyticCovectorLogVector i x (p i x)) z) := by
  let F (i j : MaximalChart) := fun x => toricAnalyticCovectorLogVector i x (v i j x)
  have hF (i j : MaximalChart) : toricAnalyticRegularLogCoefficients toricAnalyticLogRay i {i, j} (F i j) :=
    toricAnalyticRegularLogCoefficients_covectorLogVector i {i, j} (hv i j)
  have hC (i j l : MaximalChart) : EqOn (toricAnalyticNormalizeFrame (twist k) i (F i l))
      (toricAnalyticNormalizeFrame (twist k) i (F i j) + toricAnalyticNormalizeFrame (twist k) j (F j l)) torus := by
    intro z hz
    let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
    have hx : x ∈ overlap i {i, j, l} :=
      fun t _ => toricVertexMonomialChange_ne_zero 0 i (fun q => hz q (Finset.mem_univ _)) t
    let w := toricAnalyticTransportCovector (twist k) i j (v j l)
    have he := hClosed i j l hx
    change w x - v i l x + v i j x = 0 at he
    have hAt : v i l x = v i j x + w x := by
      calc
        _ = (v i j x + w x) - (w x - v i l x + v i j x) := by abel
        _ = _ := by rw [he, sub_zero]
    have hM := toricAnalyticCovectorLogVector_normalize_transport (twist k) i j (v j l) z hz
    change toricAnalyticNormalizeFrame (twist k) i (F i l) z =
      toricAnalyticNormalizeFrame (twist k) i (F i j) z + toricAnalyticNormalizeFrame (twist k) j (F j l) z
    rw [← hM]
    let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter (twist k) i))
    change toricLaurentMonomial x m • toricAnalyticCovectorLogVector i x (v i l x) =
      toricLaurentMonomial x m • toricAnalyticCovectorLogVector i x (v i j x) +
      toricLaurentMonomial x m • toricAnalyticCovectorLogVector i x (w x)
    rw [hAt, toricAnalyticCovectorLogVector_add, smul_add]
  obtain ⟨ω, c, a, hω, hc, ha, hEq⟩ :=
    toricAnalyticRegularCotangentCech_exists_algebraic k hk F hF hC
  choose p hp hP using fun i => toricAnalyticRegularLogCoefficients_exists_covector i {i} (ha i)
  have hp' (i : MaximalChart) : Differentiable ℂ (p i) := by
    apply differentiableOn_univ.mp
    simpa [toricCechPuncturedCoordinates_singleton, puncturedCoordinates] using hp i
  refine ⟨ω, c, p, hω, hc, hp', fun i j z hz => ?_⟩
  have hComp (i : MaximalChart) :
      toricAnalyticNormalizeFrame (twist k) i (fun x => toricAnalyticCovectorLogVector i x (p i x)) z =
        toricAnalyticNormalizeFrame (twist k) i (a i) z := by
    let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
    let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter (twist k) i))
    have he : toricAnalyticCovectorLogVector i x (p i x) = a i x :=
      hP i (fun t _ => toricVertexMonomialChange_ne_zero 0 i (fun q => hz q (Finset.mem_univ _)) t)
    exact congrArg (fun y : V => toricLaurentMonomial x m • y) he
  rw [hComp i, hComp j]
  exact hEq i j z hz

end

end Uniruledness.AbelianCover
