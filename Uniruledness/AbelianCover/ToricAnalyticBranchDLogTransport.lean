import Uniruledness.AbelianCover.ToricAnalyticLogCotangentRegularPart

/-!
# Transport of branch logarithmic differentials between vertices
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

theorem toricAnalyticVertexCoordinates_analyticAt
    (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J) {x : V}
    (hx : x ∈ overlap i J) :
    AnalyticAt ℂ (toricAnalyticVertexCoordinates i j) x :=
  toricComplexVertexChart_transition_analyticAt i j x (toricAnalyticVertexCoordinates_spec i j J hj hx).2.1

theorem toricComplexBranchFrameChange_analyticAt_ne_zero
    (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J) {x : V}
    (hx : x ∈ overlap i J) :
    AnalyticAt ℂ (toricComplexBranchFrameChange i j) x ∧
      toricComplexBranchFrameChange i j x ≠ 0 := by
  have h := toricAnalyticVertexCoordinates_spec i j J hj hx
  exact (toricComplexBranchFrameChange_spec i j x _ h.1.symm).imp_right And.left

theorem toricAnalyticVertexCoordinates_mapsTo_unbranched
    (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J) :
    MapsTo (toricAnalyticVertexCoordinates i j) (overlap i J ∩ toricAnalyticUnbranchedCoordinates i)
      (overlap j J ∩ toricAnalyticUnbranchedCoordinates j) := by
  intro x hx
  have h := toricAnalyticVertexCoordinates_spec i j J hj hx.1
  refine ⟨h.2.2, fun b hb => hx.2 b ?_⟩
  have hB := (toricComplexBranchFrameChange_spec i j x _ h.1.symm).2.2 b
  change β i b x = toricComplexBranchFrameChange i j x * β j b (toricAnalyticVertexCoordinates i j x) at hB
  change β j b (toricAnalyticVertexCoordinates i j x) = 0 at hb
  change β i b x = 0
  rw [hB, hb, mul_zero]

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch logarithmic form changes by the ordinary holomorphic
logarithmic differential of the overlap unit. -/
theorem toricAnalyticBranchDLog_transport (b : Fin 4) (i j : MaximalChart)
    (J : Finset MaximalChart) (hj : j ∈ J) (x : V) (hx : x ∈ overlap i J) (hβ : β i b x ≠ 0) :
    let T := toricAnalyticVertexCoordinates i j
    let m := toricComplexBranchFrameChange i j
    (toricAnalyticBranchDLog j b (T x)).comp (fderiv ℂ T x) =
      toricAnalyticBranchDLog i b x - (m x)⁻¹ • fderiv ℂ m x := by
  let T := toricAnalyticVertexCoordinates i j
  let m := toricComplexBranchFrameChange i j
  have hβEq (y : V) (hy : y ∈ overlap i J) : β i b y = m y * β j b (T y) :=
    (toricComplexBranchFrameChange_spec i j y _ (toricAnalyticVertexCoordinates_spec i j J hj hy).1.symm).2.2 b
  have hNear : β i b =ᶠ[𝓝 x] m * (β j b ∘ T) :=
    ((isOpen_puncturedCoordinates _).eventually_mem hx).mono fun y hy => hβEq y hy
  have hT := (toricAnalyticVertexCoordinates_analyticAt i j J hj hx).differentiableAt
  obtain ⟨hm, hm₀⟩ := toricComplexBranchFrameChange_analyticAt_ne_zero i j J hj hx
  have hJ := toricAnalyticBranchCoefficient_differentiable b j (T x)
  have hD : fderiv ℂ (β i b) x =
      m x • (fderiv ℂ (β j b) (T x)).comp (fderiv ℂ T x) + β j b (T x) • fderiv ℂ m x := by
    have hP := fderiv_mul hm.differentiableAt (hJ.comp x hT)
    change fderiv ℂ (m * (β j b ∘ T)) x = m x • fderiv ℂ (β j b ∘ T) x + β j b (T x) • fderiv ℂ m x at hP
    rw [← hNear.fderiv_eq, fderiv_comp x hJ hT] at hP
    exact hP
  have hJ₀ : β j b (T x) ≠ 0 := by
    intro h0
    exact hβ ((hβEq x hx).trans (by rw [h0, mul_zero]))
  apply ContinuousLinearMap.ext
  intro v
  change ((β j b (T x))⁻¹ • fderiv ℂ (β j b) (T x)) (fderiv ℂ T x v) =
    ((β i b x)⁻¹ • fderiv ℂ (β i b) x - (m x)⁻¹ • fderiv ℂ m x) v
  rw [hD, hβEq x hx]
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  have hmNZ : m x ≠ 0 := hm₀
  field_simp [hJ₀, hmNZ]
  ring

/-- Transport a Cartier-twisted covector from vertex `j` into vertex `i`. -/
def toricAnalyticTransportCovector (d : InvariantDivisor) (i j : MaximalChart) (p : V → Ω) (x : V) : Ω :=
  (toricComplexDivisorFrameChange d i j x)⁻¹ •
    (p (toricAnalyticVertexCoordinates i j x)).comp (fderiv ℂ (toricAnalyticVertexCoordinates i j) x)

theorem toricAnalyticTransportCovector_differentiableOn
    (d : InvariantDivisor) (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J)
    {p : V → Ω} (hp : DifferentiableOn ℂ p (overlap j J)) :
    DifferentiableOn ℂ (toricAnalyticTransportCovector d i j p) (overlap i J) := by
  let T := toricAnalyticVertexCoordinates i j
  let s := fun x : V => (toricComplexDivisorFrameChange d i j x)⁻¹
  have hs : DifferentiableOn ℂ s (overlap i J) := by
    apply (toricAnalyticTransportFrame_differentiableOn d i j J hj
      (differentiableOn_const (c := (1 : ℂ)))).congr
    intro x _
    change s x = s x * 1
    exact (mul_one _).symm
  have hT (x : V) (hx : x ∈ overlap i J) : AnalyticAt ℂ T x :=
    toricAnalyticVertexCoordinates_analyticAt i j J hj hx
  exact hs.fun_smul ((hp.comp (fun x hx => (hT x hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (toricAnalyticVertexCoordinates_spec i j J hj hx).2.2)).clm_comp
      (fun x hx => (hT x hx).fderiv.differentiableAt.differentiableWithinAt))

end

end Uniruledness.AbelianCover
