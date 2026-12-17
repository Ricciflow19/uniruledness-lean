import Uniruledness.AbelianCover.ToricAnalyticBranchDLogTransport

/-!
# Cartier transport of the analytic logarithmic residue sequence
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 18000000 in
/-- Transporting a logarithmic covector transports its residues by
the scalar Cartier frame change. The logarithmic differential of the
overlap unit contributes to the regular part. -/
theorem ToricAnalyticLogExpression.transport
    (d : InvariantDivisor) (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J)
    {η p : V → Ω} {r : Fin 4 → V → ℂ} (h : ToricAnalyticLogExpression j (overlap j J) η p r) :
    ∃ q : V → Ω, ToricAnalyticLogExpression i (overlap i J)
      (toricAnalyticTransportCovector d i j η) q (fun b => toricAnalyticTransportFrame d i j (r b)) := by
  let T := toricAnalyticVertexCoordinates i j
  let m := toricComplexBranchFrameChange i j
  let κ := fun x => (m x)⁻¹ • fderiv ℂ m x
  let R := fun b => toricAnalyticTransportFrame d i j (r b)
  let q := fun x => toricAnalyticTransportCovector d i j p x - ∑ b, R b x • κ x
  have hR (b : Fin 4) : DifferentiableOn ℂ (R b) (overlap i J) :=
    toricAnalyticTransportFrame_differentiableOn d i j J hj (h.2.1 b)
  have hM (x : V) (hx : x ∈ overlap i J) : AnalyticAt ℂ m x ∧ m x ≠ 0 :=
    toricComplexBranchFrameChange_analyticAt_ne_zero i j J hj hx
  have hκ : DifferentiableOn ℂ κ (overlap i J) := by
    apply DifferentiableOn.fun_smul
    · exact fun x hx => ((hM x hx).1.inv (hM x hx).2).differentiableAt.differentiableWithinAt
    · exact fun x hx => (hM x hx).1.fderiv.differentiableAt.differentiableWithinAt
  have hQ : DifferentiableOn ℂ q (overlap i J) := by
    apply (toricAnalyticTransportCovector_differentiableOn d i j J hj h.1).fun_sub
    apply DifferentiableOn.fun_sum
    intro b _
    exact (hR b).fun_smul hκ
  refine ⟨q, hQ, hR, fun x hx => ?_⟩
  have hx' := toricAnalyticVertexCoordinates_mapsTo_unbranched i j J hj hx
  have hη := h.2.2 hx'
  change η (T x) = p (T x) + ∑ b, r b (T x) • toricAnalyticBranchDLog j b (T x) at hη
  let s := (toricComplexDivisorFrameChange d i j x)⁻¹
  apply ContinuousLinearMap.ext
  intro v
  have hTerm (b : Fin 4) :
      s * (r b (T x) * toricAnalyticBranchDLog j b (T x) (fderiv ℂ T x v)) =
        R b x * toricAnalyticBranchDLog i b x v - R b x * κ x v := by
    have he := congrArg (fun L : Ω => L v) (toricAnalyticBranchDLog_transport b i j J hj x hx.1 (hx.2 b))
    change toricAnalyticBranchDLog j b (T x) (fderiv ℂ T x v) =
      (toricAnalyticBranchDLog i b x - κ x) v at he
    rw [he, sub_apply]
    change s * (r b (T x) * _) = (s * r b (T x)) * _ - (s * r b (T x)) * _
    ring
  change (s • (η (T x)).comp (fderiv ℂ T x)) v =
    (q x + ∑ b, R b x • toricAnalyticBranchDLog i b x) v
  rw [hη]
  simp only [q, toricAnalyticTransportCovector, smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, sum_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  change s * p (T x) (fderiv ℂ T x v) + _ =
    s * p (T x) (fderiv ℂ T x v) - _ + _
  simp only [hTerm, Finset.sum_sub_distrib]
  abel

end

end Uniruledness.AbelianCover
