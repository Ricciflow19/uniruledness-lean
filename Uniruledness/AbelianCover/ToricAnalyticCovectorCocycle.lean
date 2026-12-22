import Uniruledness.AbelianCover.ToricAnalyticLogCotangentCech

/-!
# The analytic Cartier covector cocycle on triple intersections
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

theorem toricAnalyticTransportCovector_sub
    (d : InvariantDivisor) (i j : MaximalChart) (p q : V → Ω) :
    toricAnalyticTransportCovector d i j (p - q) =
      toricAnalyticTransportCovector d i j p - toricAnalyticTransportCovector d i j q := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp [toricAnalyticTransportCovector, smul_eq_mul, mul_sub]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual covector transport is transitive on triple overlaps,
by the derivative chain rule and the Cartier unit cocycle. -/
theorem toricAnalyticTransportCovector_cocycle
    (d : InvariantDivisor) (i j l : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J) (hl : l ∈ J)
    (p : V → Ω) :
    EqOn (toricAnalyticTransportCovector d i j (toricAnalyticTransportCovector d j l p))
      (toricAnalyticTransportCovector d i l p) (overlap i J) := by
  let T := toricAnalyticVertexCoordinates i j
  let S := toricAnalyticVertexCoordinates j l
  let L := toricAnalyticVertexCoordinates i l
  have hEq (x : V) (hx : x ∈ overlap i J) : S (T x) = L x := by
    have hT := (toricAnalyticVertexCoordinates_spec i j J hj hx).1
    exact congrArg (toricComplexVertexChart l) hT
  intro x hx
  have hT := toricAnalyticVertexCoordinates_spec i j J hj hx
  have hL := toricAnalyticVertexCoordinates_spec i l J hl hx
  have he : (S ∘ T) =ᶠ[𝓝 x] L :=
    ((isOpen_puncturedCoordinates _).eventually_mem hx).mono fun y hy => hEq y hy
  have hD : fderiv ℂ L x = (fderiv ℂ S (T x)).comp (fderiv ℂ T x) :=
    (he.fderiv_eq (𝕜 := ℂ)).symm.trans (fderiv_comp x
      (toricAnalyticVertexCoordinates_analyticAt j l J hl hT.2.2).differentiableAt
      (toricAnalyticVertexCoordinates_analyticAt i j J hj hx).differentiableAt)
  have hU := toricComplexDivisorFrameChange_cocycle d i j l x (T x) (L x) hT.1.symm hL.1.symm
  apply ContinuousLinearMap.ext
  intro v
  change (toricComplexDivisorFrameChange d i j x)⁻¹ *
      ((toricComplexDivisorFrameChange d j l (T x))⁻¹ * p (S (T x)) (fderiv ℂ S (T x) (fderiv ℂ T x v))) =
    (toricComplexDivisorFrameChange d i l x)⁻¹ * p (L x) (fderiv ℂ L x v)
  rw [hEq x hx, hD, ContinuousLinearMap.comp_apply, hU, mul_inv_rev, mul_assoc]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAnalyticCovectorCechDOne_comp_zero
    (d : InvariantDivisor) (p : MaximalChart → V → Ω) (i j l : MaximalChart) :
    EqOn (toricAnalyticCovectorCechDOne d (toricAnalyticCovectorCechDZero d p) i j l) 0
      (overlap i {i, j, l}) := by
  intro x hx
  change (toricAnalyticTransportCovector d i j (toricAnalyticTransportCovector d j l (p l) - p j) -
    (toricAnalyticTransportCovector d i l (p l) - p i) + (toricAnalyticTransportCovector d i j (p j) - p i)) x = 0
  rw [toricAnalyticTransportCovector_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  have he := toricAnalyticTransportCovector_cocycle d i j l {i, j, l} (by simp) (by simp) (p l) hx
  rw [he]
  abel

end

end Uniruledness.AbelianCover
