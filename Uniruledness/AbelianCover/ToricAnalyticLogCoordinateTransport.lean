import Uniruledness.AbelianCover.ToricAnalyticLogRay
import Uniruledness.AbelianCover.ToricAnalyticBranchDLogTransport

/-!
# The common logarithmic coordinates of toric covectors
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

private theorem torus_subset_overlap (i : MaximalChart) (J : Finset MaximalChart) :
    torus ⊆ overlap i J := fun _ hz t _ => hz t (Finset.mem_univ _)

private theorem toricAnalyticVertexCoordinates_monomial (i j : MaximalChart) (x : V) (hx : x ∈ torus) :
    toricAnalyticVertexCoordinates i j x = toricMonomialMap (toricVertexChangeExponents i j) x := by
  have h := toricAnalyticVertexCoordinates_spec i j {i, j} (by simp) (torus_subset_overlap i _ hx)
  exact toricComplexVertexMap_eq_monomial i j _ _ (fun t => hx t (Finset.mem_univ _)) h.1.symm

set_option backward.isDefEq.respectTransparency false in
theorem toricAnalyticVertexCoordinates_fderiv_single (i j : MaximalChart)
    (x : V) (hx : x ∈ torus) (r t : Fin 3) :
    fderiv ℂ (toricAnalyticVertexCoordinates i j) x (Pi.single t 1) r =
      toricAnalyticVertexCoordinates i j x r * (toricVertexChangeExponents i j r t : ℂ) * (x t)⁻¹ := by
  let T := toricAnalyticVertexCoordinates i j
  let A := toricVertexChangeExponents i j
  let P := toricMonomialMap A
  have hNear : T =ᶠ[𝓝 x] P :=
    ((isOpen_puncturedCoordinates _).eventually_mem hx).mono (toricAnalyticVertexCoordinates_monomial i j)
  have he := congrFun₂ (toricMonomialMap_jacobian A x (fun t => hx t (Finset.mem_univ _))) r t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  change fderiv ℂ P x (Pi.single t 1) r = P x r * (A r t : ℂ) * (x t)⁻¹ at he
  change fderiv ℂ T x (Pi.single t 1) r = T x r * (A r t : ℂ) * (x t)⁻¹
  rw [hNear.fderiv_eq, hNear.eq_of_nhds]
  exact he

/-- The vertex logarithmic vector of an ordinary covector. -/
def toricAnalyticCovectorLogVector (i : MaximalChart) (x : V) (p : Ω) : V :=
  toricAnalyticLogCoordinates i x (fun t => p (Pi.single t 1))

theorem toricAnalyticCovectorLogVector_smul (i : MaximalChart) (x : V) (s : ℂ) (p : Ω) :
    toricAnalyticCovectorLogVector i x (s • p) = s • toricAnalyticCovectorLogVector i x p := by
  unfold toricAnalyticCovectorLogVector toricAnalyticLogCoordinates
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [smul_apply, smul_eq_mul, smul_smul]
  exact congrArg (fun u : ℂ => u • (fun r => (dualCharacter i t r : ℂ))) (mul_left_comm _ _ _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 19000000 in
/-- Ordinary cotangent pullback along the monomial coordinate change
leaves the vector in the fixed logarithmic basis unchanged. -/
theorem toricAnalyticCovectorLogVector_chartChange
    (i j : MaximalChart) (x : V) (hx : x ∈ torus) (p : Ω) :
    let T := toricAnalyticVertexCoordinates i j
    toricAnalyticCovectorLogVector i x (p.comp (fderiv ℂ T x)) =
      toricAnalyticCovectorLogVector j (T x) p := by
  let T := toricAnalyticVertexCoordinates i j
  let A := toricVertexChangeExponents i j
  let y := T x
  have hD (t : Fin 3) :
      p (fderiv ℂ T x (Pi.single t 1)) =
        ∑ r : Fin 3, (y r * (A r t : ℂ) * (x t)⁻¹) * p (Pi.single r 1) := by
    conv_lhs => rw [pi_eq_sum_univ' (fderiv ℂ T x (Pi.single t 1))]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl (fun r _ => congrArg (· * p (Pi.single r 1))
      (toricAnalyticVertexCoordinates_fderiv_single i j x hx r t))
  have hBasis (r u : Fin 3) :
      (∑ t : Fin 3, (A r t : ℂ) * (dualCharacter i t u : ℂ)) = (dualCharacter j r u : ℂ) := by
    have he := congrFun (fromChartCoordinates_chart i (dualCharacter j r)) u
    change (∑ t : Fin 3, A r t • dualCharacter i t) u = dualCharacter j r u at he
    simp only [Finset.sum_apply, zsmul_eq_mul] at he
    exact_mod_cast he
  funext u
  change toricAnalyticCovectorLogVector i x (p.comp (fderiv ℂ T x)) u =
    toricAnalyticCovectorLogVector j y p u
  simp only [toricAnalyticCovectorLogVector, toricAnalyticLogCoordinates, ContinuousLinearMap.comp_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hD]
  calc
    _ = ∑ t : Fin 3, ∑ r : Fin 3, (y r * p (Pi.single r 1)) * ((A r t : ℂ) * (dualCharacter i t u : ℂ)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      have hx₀ := hx t (Finset.mem_univ t)
      field_simp [hx₀]
    _ = ∑ r : Fin 3, ∑ t : Fin 3, (y r * p (Pi.single r 1)) * ((A r t : ℂ) * (dualCharacter i t u : ℂ)) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, hBasis]

set_option backward.isDefEq.respectTransparency false in
/-- On the common torus, Cartier normalization cancels the scalar
transport of the covector as well as the coordinate derivative. -/
theorem toricAnalyticCovectorLogVector_normalize_transport
    (d : InvariantDivisor) (i j : MaximalChart) (p : V → Ω) (z : V) (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame d i (fun x => toricAnalyticCovectorLogVector i x
      (toricAnalyticTransportCovector d i j p x)) z =
    toricAnalyticNormalizeFrame d j (fun x => toricAnalyticCovectorLogVector j x (p x)) z := by
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  have hx : x ∈ torus := fun t _ => toricVertexMonomialChange_ne_zero 0 i (fun u => hz u (Finset.mem_univ _)) t
  funext t
  let Vj := fun y => toricAnalyticCovectorLogVector j y (p y) t
  let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i))
  have hLocal : toricAnalyticCovectorLogVector i x (toricAnalyticTransportCovector d i j p x) t =
      toricAnalyticTransportFrame d i j Vj x := by
    unfold toricAnalyticTransportCovector
    rw [toricAnalyticCovectorLogVector_smul, toricAnalyticCovectorLogVector_chartChange i j x hx]
    rfl
  change toricLaurentMonomial x m • toricAnalyticCovectorLogVector i x
    (toricAnalyticTransportCovector d i j p x) t = toricAnalyticNormalizeFrame d j Vj z
  rw [hLocal]
  exact toricAnalyticNormalizeFrame_transport d i j Vj z hz

end

end Uniruledness.AbelianCover
