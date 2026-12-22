import Uniruledness.AbelianCover.ToricAnalyticCovectorCocycle
import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf
import Uniruledness.AbelianCover.CotangentCechComplex
import Uniruledness.AbelianCover.ToricWallDeRhamPeriod
import Uniruledness.AbelianCover.ToricAnalyticBranchTwistTransport

/-!
# Ordinary coordinates of the actual analytic cotangent Čech complex
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev C := toricComplexVertexChart
private abbrev U := toricAnalyticVertexOpen
private abbrev P := holomorphicCotangentPresheaf C
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

/-- The untwisted geometric cotangent frames use the zero divisor. -/
def toricTrivialCotangentDivisor : InvariantDivisor := liftCoordinates ⟨0,0,-(0 : ℤ)⟩

set_option maxHeartbeats 3000000 in
/-- Actual holomorphic cotangent sections in the vertex charts have
exactly the ordinary Laurent-coordinate domain of the intersection. -/
theorem toricCotangentChartDomain_eq (i : MaximalChart) (J : Finset MaximalChart) :
    cotangentChartDomain C (J.inf U) i = overlap i J := by
  ext x
  rw [← toricComplexVertexMap_mem_analyticCech_intersection i J x]
  change (x ∈ (C i).target ∧ toricComplexVertexMap i x ∈ J.inf U) ↔ _
  rw [toricComplexVertexChart_target_univ]
  simp

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricTrivialCotangent_transport_eq (i j : MaximalChart) (J : Finset MaximalChart)
    (hj : j ∈ J) (p : V → Ω) (x : V) (hx : x ∈ overlap i J) :
    toricAnalyticTransportCovector toricTrivialCotangentDivisor i j p x =
      (p (((C i).symm.trans (C j)) x)).comp (fderiv ℂ ((C i).symm.trans (C j)) x) := by
  have hT := (toricAnalyticVertexCoordinates_spec i j J hj hx).1
  have h := toricComplexDivisorFrameChange_negativeH 0 i j x (toricAnalyticVertexCoordinates i j x) hT.symm
  change toricComplexDivisorFrameChange toricTrivialCotangentDivisor i j x = _ at h
  unfold toricAnalyticTransportCovector
  rw [h,pow_zero,inv_one,one_smul]
  rfl

/-- The usual complex covector coefficients of an actual cotangent
section on a finite vertex intersection. -/
def toricCotangentCechCoordinates (J : Finset MaximalChart)
    (b : ModulePresheafCechSection P U J) (i : MaximalChart) : V → Ω :=
  holomorphicCotangentCoordinates C (J.inf U) b i

theorem toricCotangentCechCoordinates_differentiableOn (J : Finset MaximalChart)
    (b : ModulePresheafCechSection P U J) (i : MaximalChart) :
    DifferentiableOn ℂ (toricCotangentCechCoordinates J b i) (overlap i J) := by
  rw [← toricCotangentChartDomain_eq]
  exact holomorphicCotangentCoordinates_differentiableOn C _ b i

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCotangentCechCoordinates_restrict {J T : Finset MaximalChart}
    (h : J ⊆ T) (b : ModulePresheafCechSection P U J) (i : MaximalChart)
    (x : V) (hx : x ∈ overlap i T) :
    toricCotangentCechCoordinates T (modulePresheafCechRes P U h b) i x =
      toricCotangentCechCoordinates J b i x := by
  have hxT : x ∈ cotangentChartDomain C (T.inf U) i := (toricCotangentChartDomain_eq i T).symm ▸ hx
  have hxJ : x ∈ cotangentChartDomain C (J.inf U) i :=
    (toricCotangentChartDomain_eq i J).symm ▸ toricCechPuncturedCoordinates_mono i h hx
  unfold toricCotangentCechCoordinates
  rw [holomorphicCotangentCoordinates_apply C _ _ i x hxT,holomorphicCotangentCoordinates_apply C _ _ i x hxJ]
  rfl

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCotangentCechCoordinates_transport (J : Finset MaximalChart)
    (b : ModulePresheafCechSection P U J) (i j : MaximalChart) (hj : j ∈ J)
    (x : V) (hx : x ∈ overlap i J) :
    toricCotangentCechCoordinates J b i x =
      toricAnalyticTransportCovector toricTrivialCotangentDivisor i j
        (toricCotangentCechCoordinates J b j) x := by
  have hxD : x ∈ cotangentChartDomain C (J.inf U) i := (toricCotangentChartDomain_eq i J).symm ▸ hx
  have hT := (toricAnalyticVertexCoordinates_spec i j J hj hx).2.1
  rw [toricTrivialCotangent_transport_eq i j J hj _ x hx]
  exact holomorphicCotangentCoordinates_chartChange C _ b i j x hxD hT.2

/-- The covector coefficients of a Čech edge section in its left chart. -/
def toricCotangentEdgeCoordinates (b : ModulePresheafCechOne P U) (i j : MaximalChart) : V → Ω :=
  toricCotangentCechCoordinates {i,j} (b i j) i

theorem toricCotangentEdgeCoordinates_differentiableOn (b : ModulePresheafCechOne P U) (i j : MaximalChart) :
    DifferentiableOn ℂ (toricCotangentEdgeCoordinates b i j) (overlap i {i,j}) :=
  toricCotangentCechCoordinates_differentiableOn _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cocycle of actual holomorphic cotangent sections is a cocycle of
ordinary covectors under the untwisted chart transition. -/
theorem toricCotangentEdgeCoordinates_closed (b : ModulePresheafCechOne P U)
    (hb : modulePresheafCechDifferentialOne P U b = 0) (i j l : MaximalChart) :
    EqOn (toricAnalyticCovectorCechDOne toricTrivialCotangentDivisor (toricCotangentEdgeCoordinates b) i j l)
      0 (overlap i {i,j,l}) := by
  intro x hx
  let J : Finset MaximalChart := {i,j,l}
  have hxD : x ∈ cotangentChartDomain C (J.inf U) i := (toricCotangentChartDomain_eq i J).symm ▸ hx
  let r := fun (F : Finset MaximalChart) (h : F ⊆ J) (v : ModulePresheafCechSection P U F) =>
    modulePresheafCechRes P U h v
  have hEq : r {j,l} (by simp [J]) (b j l) - r {i,l} (by simp [J]) (b i l) +
      r {i,j} (by simp [J]) (b i j) = 0 := congrFun (congrFun (congrFun hb i) j) l
  have hRestrict (F : Finset MaximalChart) (h : F ⊆ J) (v : ModulePresheafCechSection P U F) :
      (r F h v).val i ⟨x,hxD⟩ = toricCotangentCechCoordinates F v i x := by
    rw [← toricCotangentCechCoordinates_restrict h v i x hx]
    exact (holomorphicCotangentCoordinates_apply C _ _ i x hxD).symm
  have h := congrArg (fun v : ModulePresheafCechSection P U J => v.val i ⟨x,hxD⟩) hEq
  change (r {j,l} (by simp [J]) (b j l)).val i ⟨x,hxD⟩ -
    (r {i,l} (by simp [J]) (b i l)).val i ⟨x,hxD⟩ +
      (r {i,j} (by simp [J]) (b i j)).val i ⟨x,hxD⟩ = 0 at h
  rw [hRestrict,hRestrict,hRestrict] at h
  have hxJL : x ∈ overlap i {j,l} := toricCechPuncturedCoordinates_mono i (by simp [J]) hx
  rw [toricCotangentCechCoordinates_transport {j,l} (b j l) i j (by simp) x hxJL] at h
  exact h

end
end Uniruledness.AbelianCover
