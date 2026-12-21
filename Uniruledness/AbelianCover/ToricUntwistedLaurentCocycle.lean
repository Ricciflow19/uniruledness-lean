import Uniruledness.AbelianCover.ToricAnalyticCotangentCechCoordinates
import Uniruledness.AbelianCover.ToricConstantCovectorCoordinates
import Uniruledness.AbelianCover.ToricConstantCechCovectorComparison

/-!
# The constant Laurent coefficient of untwisted analytic cotangent cocycles
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)
private abbrev d := toricTrivialCotangentDivisor
private abbrev O := toricLaurentChartExponentEquiv 0
private abbrev zeroWeight : Ray := ⟨0,0,0⟩

private theorem trivialDivisor_zero (a : Fin 6) : d a = 0 := by fin_cases a <;> decide

private theorem zeroOrder (a : Fin 6) : rayPairing a (toricLaurentExponent zeroWeight) + d a = 0 := by
  have hz : toricLaurentExponent zeroWeight = 0 := by funext k; fin_cases k <;> rfl
  rw [hz, map_zero,trivialDivisor_zero,zero_add]

/-- Express a local covector in the common logarithmic torus frame. -/
def toricUntwistedCovectorFrame (i : MaximalChart) (p : V → Ω) : V → V :=
  toricAnalyticNormalizeFrame d i (fun x => toricAnalyticCovectorLogVector i x (p x))

theorem toricUntwistedCovectorFrame_differentiableOn (i : MaximalChart) (J : Finset MaximalChart)
    {p : V → Ω} (hp : DifferentiableOn ℂ p (overlap i J)) :
    DifferentiableOn ℂ (toricUntwistedCovectorFrame i p) torus := by
  have h := toricAnalyticRegularLogCoefficients_covectorLogVector i J hp
  exact toricAnalyticNormalizeFrame_differentiableOn _ _ (h.1.mono (fun _ hx t _ => hx t (Finset.mem_univ _)))

theorem toricUntwistedCovectorFrame_add (i : MaximalChart) (p q : V → Ω) :
    toricUntwistedCovectorFrame i (p + q) =
      toricUntwistedCovectorFrame i p + toricUntwistedCovectorFrame i q := by
  funext z
  unfold toricUntwistedCovectorFrame toricAnalyticNormalizeFrame
  simp only [Pi.add_apply,toricAnalyticCovectorLogVector_add,smul_add]

theorem toricUntwistedCovectorFrame_smul (i : MaximalChart) (s : ℂ) (p : V → Ω) :
    toricUntwistedCovectorFrame i (s • p) = s • toricUntwistedCovectorFrame i p := by
  funext z
  unfold toricUntwistedCovectorFrame toricAnalyticNormalizeFrame
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  let μ := toricLaurentMonomial x (toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i)))
  change μ • toricAnalyticCovectorLogVector i x (s • p x) = s • (μ • toricAnalyticCovectorLogVector i x (p x))
  rw [toricAnalyticCovectorLogVector_smul]
  exact smul_comm μ s _

private theorem frame_sub (i : MaximalChart) (p q : V → Ω) :
    toricUntwistedCovectorFrame i (p - q) =
      toricUntwistedCovectorFrame i p - toricUntwistedCovectorFrame i q := by
  have h := toricUntwistedCovectorFrame_add i (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem frame_transport (i j : MaximalChart) (p : V → Ω) (z : V) (hz : z ∈ torus) :
    toricUntwistedCovectorFrame i (toricAnalyticTransportCovector d i j p) z =
      toricUntwistedCovectorFrame j p z :=
  toricAnalyticCovectorLogVector_normalize_transport d i j p z hz

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem vertexConstant_zero (i : MaximalChart) (p : V → V)
    (hp : toricAnalyticRegularLogCoefficients toricAnalyticLogRay i {i} p) :
    toricLaurentCoefficient (toricAnalyticNormalizeFrame d i p) (O zeroWeight) = 0 := by
  apply toricRayEvaluation_injective i
  funext t
  change toricAnalyticLogRay (chartFacet i t) (toricLaurentCoefficient (toricAnalyticNormalizeFrame d i p) (O zeroWeight)) =
    toricAnalyticLogRay (chartFacet i t) 0
  rw [map_zero]
  exact toricAnalyticRegularLogCoefficients_zero_residue toricAnalyticLogRay d {i} i (by simp) hp zeroWeight
    (chartFacet i t) (by
      rw [mem_cechCommonRays]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst j
      exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩) (zeroOrder _)

theorem toricUntwistedCovectorFrame_vertexConstant_zero (i : MaximalChart) (p : V → Ω)
    (hp : Differentiable ℂ p) :
    toricLaurentCoefficient (toricUntwistedCovectorFrame i p) (O zeroWeight) = 0 :=
  vertexConstant_zero i _ (toricAnalyticRegularLogCoefficients_covectorLogVector i {i} hp.differentiableOn)

theorem toricUntwistedCovectorConstant_congr (i : MaximalChart) (J : Finset MaximalChart) {p q : V → Ω}
    (h : EqOn p q (overlap i J)) :
    toricLaurentCoefficient (toricUntwistedCovectorFrame i p) (O zeroWeight) =
      toricLaurentCoefficient (toricUntwistedCovectorFrame i q) (O zeroWeight) := by
  apply toricLaurentCoefficient_congr_torus
  intro z hz
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  have hx : x ∈ overlap i J :=
    fun t _ => toricVertexMonomialChange_ne_zero 0 i (fun j => hz j (Finset.mem_univ _)) t
  unfold toricUntwistedCovectorFrame toricAnalyticNormalizeFrame
  change _ • toricAnalyticCovectorLogVector i x (p x) =
    _ • toricAnalyticCovectorLogVector i x (q x)
  rw [h hx]


private theorem coefficient_const (u : V) :
    toricLaurentCoefficient (fun _ : V => u) (O zeroWeight) = u := by
  have hO : O zeroWeight = zeroWeight := by decide
  rw [hO]
  let a (m : Ray) : V := if m = zeroWeight then u else 0
  have ha : ToricLaurentNormallySummable a := by
    intro r hr
    have hs : (fun m : Ray => ‖a m‖ * toricLaurentRadiusWeight r m) =
        fun m => if m = zeroWeight then ‖u‖ * toricLaurentRadiusWeight r zeroWeight else 0 := by
      funext m
      by_cases hm : m = zeroWeight <;> simp [a,hm]
    rw [hs]
    exact (hasSum_ite_eq zeroWeight _).summable
  have hEq : EqOn (fun _ : V => u) (fun z => ∑' m : Ray, toricLaurentMonomial z m • a m) torus := by
    intro z hz
    have ht : (fun m : Ray => toricLaurentMonomial z m • a m) = fun m => if m = zeroWeight then u else 0 := by
      funext m
      by_cases hm : m = zeroWeight <;> simp [a,hm,zeroWeight,toricLaurentMonomial]
    change u = ∑' m : Ray, toricLaurentMonomial z m • a m
    rw [ht,(hasSum_ite_eq zeroWeight u).tsum_eq]
  rw [toricLaurentCoefficient_congr_torus hEq,toricLaurentCoefficient_tsum_monomial a ha]
  simp [a]

/-- The canonical constant weight of an analytic covector edge. -/
def toricUntwistedCovectorConstant (i : MaximalChart) (p : V → Ω) : V :=
  toricLaurentCoefficient (toricUntwistedCovectorFrame i p) (O zeroWeight)

theorem toricUntwistedCovectorConstant_add (i : MaximalChart) (J : Finset MaximalChart) {p q : V → Ω}
    (hp : DifferentiableOn ℂ p (overlap i J)) (hq : DifferentiableOn ℂ q (overlap i J)) :
    toricUntwistedCovectorConstant i (p + q) =
      toricUntwistedCovectorConstant i p + toricUntwistedCovectorConstant i q := by
  unfold toricUntwistedCovectorConstant
  rw [toricUntwistedCovectorFrame_add,toricLaurentCoefficient_add
    (toricUntwistedCovectorFrame_differentiableOn i J hp) (toricUntwistedCovectorFrame_differentiableOn i J hq)]

theorem toricUntwistedCovectorConstant_smul (i : MaximalChart) (J : Finset MaximalChart) {p : V → Ω}
    (hp : DifferentiableOn ℂ p (overlap i J)) (r : ℂ) :
    toricUntwistedCovectorConstant i (r • p) = r • toricUntwistedCovectorConstant i p := by
  unfold toricUntwistedCovectorConstant
  rw [toricUntwistedCovectorFrame_smul]
  let L : V →L[ℂ] V := r • ContinuousLinearMap.id ℂ V
  exact toricLaurentCoefficient_map (toricUntwistedCovectorFrame_differentiableOn i J hp) L _

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The constant coefficients of the analytic covector cocycle satisfy
the finite logarithmic residue and cocycle equations. -/
theorem toricUntwistedCovectorConstant_cycles (p : MaximalChart → MaximalChart → V → Ω)
    (hp : ∀ i j, DifferentiableOn ℂ (p i j) (overlap i {i,j}))
    (hClosed : ∀ i j l, EqOn (toricAnalyticCovectorCechDOne d p i j l) 0 (overlap i {i,j,l})) :
    (fun i j => toricUntwistedCovectorConstant i (p i j)) ∈ toricConstantCovectorCycles := by
  refine ⟨?_,?_⟩
  · intro i j l
    have hDiff (a b : MaximalChart) := toricUntwistedCovectorFrame_differentiableOn a {a,b} (hp a b)
    have hF : EqOn (toricUntwistedCovectorFrame i (p i l))
        (toricUntwistedCovectorFrame i (p i j) + toricUntwistedCovectorFrame j (p j l)) torus := by
      intro z hz
      let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
      have hx : x ∈ overlap i {i,j,l} :=
        fun t _ => toricVertexMonomialChange_ne_zero 0 i (fun q => hz q (Finset.mem_univ _)) t
      have he := hClosed i j l hx
      change toricAnalyticTransportCovector d i j (p j l) x - p i l x + p i j x = 0 at he
      have hVal : p i l x = p i j x + toricAnalyticTransportCovector d i j (p j l) x := by
        calc
          _ = (p i j x + toricAnalyticTransportCovector d i j (p j l) x) -
            (toricAnalyticTransportCovector d i j (p j l) x - p i l x + p i j x) := by abel
          _ = _ := by rw [he,sub_zero]
      change toricUntwistedCovectorFrame i (p i l) z =
        toricUntwistedCovectorFrame i (p i j) z + toricUntwistedCovectorFrame j (p j l) z
      rw [← frame_transport i j (p j l) z hz]
      let μ := toricLaurentMonomial x (toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i)))
      change μ • toricAnalyticCovectorLogVector i x (p i l x) =
        μ • toricAnalyticCovectorLogVector i x (p i j x) +
        μ • toricAnalyticCovectorLogVector i x (toricAnalyticTransportCovector d i j (p j l) x)
      rw [hVal,toricAnalyticCovectorLogVector_add,smul_add]
    exact (toricLaurentCoefficient_congr_torus hF _).trans (toricLaurentCoefficient_add (hDiff i j) (hDiff j l) _)
  · intro i j a ha
    exact toricAnalyticRegularLogCoefficients_zero_residue toricAnalyticLogRay d {i,j} i (by simp)
      (toricAnalyticRegularLogCoefficients_covectorLogVector i {i,j} (hp i j)) zeroWeight a ha (zeroOrder a)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine analytic boundary has vanishing constant weight. -/
theorem toricUntwistedCovectorConstant_boundary (p : MaximalChart → V → Ω)
    (hp : ∀ i, Differentiable ℂ (p i)) (i j : MaximalChart) :
    toricUntwistedCovectorConstant i (toricAnalyticCovectorCechDZero d p i j) = 0 := by
  unfold toricUntwistedCovectorConstant toricAnalyticCovectorCechDZero
  rw [frame_sub]
  have hEq : EqOn (toricUntwistedCovectorFrame i (toricAnalyticTransportCovector d i j (p j)) -
      toricUntwistedCovectorFrame i (p i))
      (toricUntwistedCovectorFrame j (p j) - toricUntwistedCovectorFrame i (p i)) torus :=
    fun z hz => congrArg (fun v : V => v - toricUntwistedCovectorFrame i (p i) z) (frame_transport i j (p j) z hz)
  rw [toricLaurentCoefficient_congr_torus hEq,toricLaurentCoefficient_sub
    (toricUntwistedCovectorFrame_differentiableOn j {j} (hp j).differentiableOn)
    (toricUntwistedCovectorFrame_differentiableOn i {i} (hp i).differentiableOn),
    toricUntwistedCovectorFrame_vertexConstant_zero j (p j) (hp j),
    toricUntwistedCovectorFrame_vertexConstant_zero i (p i) (hp i),sub_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the constant Laurent coefficients of an analytic
cocycle produces regular entire covector primitives on the vertices. -/
theorem toricUntwistedCovectorConstant_exists_boundary
    (v : MaximalChart → MaximalChart → V → Ω)
    (hv : ∀ i j, DifferentiableOn ℂ (v i j) (overlap i {i,j}))
    (hClosed : ∀ i j l, EqOn (toricAnalyticCovectorCechDOne d v i j l) 0 (overlap i {i,j,l}))
    (hZero : ∀ i j, toricUntwistedCovectorConstant i (v i j) = 0) :
    ∃ p : MaximalChart → V → Ω, (∀ i, Differentiable ℂ (p i)) ∧
      ∀ i j, EqOn (v i j) (toricAnalyticCovectorCechDZero d p i j) (overlap i {i,j}) := by
  obtain ⟨ω,c,p,hω,hωC,hp,hEq⟩ := toricRegularCovectorCech_exists_algebraic 0 (le_refl 0) v hv hClosed
  have hLaurent (i j : MaximalChart) :
      EqOn (toricUntwistedCovectorFrame i (v i j))
        ((fun _ => c i j) + (toricUntwistedCovectorFrame j (p j) - toricUntwistedCovectorFrame i (p i))) torus :=
    hEq i j
  have hD (i : MaximalChart) := toricUntwistedCovectorFrame_differentiableOn i {i} (hp i).differentiableOn
  have hC (i j : MaximalChart) : c i j = 0 := by
    have h := toricLaurentCoefficient_congr_torus (hLaurent i j) (O zeroWeight)
    rw [toricLaurentCoefficient_add (differentiableOn_const (c := c i j)) ((hD j).sub (hD i)),
      coefficient_const,toricLaurentCoefficient_sub (hD j) (hD i),
      toricUntwistedCovectorFrame_vertexConstant_zero j (p j) (hp j),
      toricUntwistedCovectorFrame_vertexConstant_zero i (p i) (hp i),sub_zero,add_zero] at h
    exact h.symm.trans (hZero i j)
  refine ⟨p,hp,fun i j => ?_⟩
  have hDiff : DifferentiableOn ℂ (toricAnalyticCovectorCechDZero d p i j) (overlap i {i,j}) :=
    (toricAnalyticTransportCovector_differentiableOn d i j {i,j} (by simp) (hp j).differentiableOn).sub
      (hp i).differentiableOn
  have hDense : Dense torus := by
    simpa [puncturedCoordinates,Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  apply continuousOn_eqOn_of_dense_normed hDense (isOpen_puncturedCoordinates _) (hv i j).continuousOn hDiff.continuousOn
  intro x hx
  have hx₀ (t : Fin 3) : x t ≠ 0 := hx.2 t (Finset.mem_univ _)
  let z := toricMonomialMap (toricVertexChangeExponents i 0) x
  have hz : z ∈ torus := fun t _ => toricVertexMonomialChange_ne_zero i 0 hx₀ t
  have hPoint := (toricComplexVertexMap_monomial_change 0 i z (fun t => hz t (Finset.mem_univ t))).trans
    (toricComplexVertexMap_monomial_change i 0 x hx₀)
  have hBack := (toricComplexVertexMap_openEmbedding i).injective hPoint
  have hFrame : toricUntwistedCovectorFrame i (v i j) z =
      toricUntwistedCovectorFrame i (toricAnalyticCovectorCechDZero d p i j) z := by
    rw [hLaurent i j hz,hC i j]
    change 0 + (toricUntwistedCovectorFrame j (p j) z - toricUntwistedCovectorFrame i (p i) z) = _
    rw [zero_add,toricAnalyticCovectorCechDZero,frame_sub,Pi.sub_apply,frame_transport i j (p j) z hz]
  unfold toricUntwistedCovectorFrame toricAnalyticNormalizeFrame at hFrame
  rw [hBack] at hFrame
  let μ := toricLaurentMonomial x (toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i)))
  have hNZ : μ ≠ 0 := by
    unfold μ toricLaurentMonomial
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hx₀ 0)) (zpow_ne_zero _ (hx₀ 1))) (zpow_ne_zero _ (hx₀ 2))
  apply toricAnalyticCovectorLogVector_injective i x hx₀
  apply smul_right_injective V hNZ
  exact hFrame

end
end Uniruledness.AbelianCover
