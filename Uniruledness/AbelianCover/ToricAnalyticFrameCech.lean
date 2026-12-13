import Uniruledness.AbelianCover.ToricAnalyticFrameTransport
import Uniruledness.AbelianCover.DenseHolomorphicExtension

/-!
# Scalar Čech operations in analytic toric Cartier frames
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

theorem toricAnalyticNormalizeFrame_add (d : InvariantDivisor) (i : MaximalChart)
    (f g : V → ℂ) (z : V) :
    toricAnalyticNormalizeFrame d i (f + g) z =
      toricAnalyticNormalizeFrame d i f z + toricAnalyticNormalizeFrame d i g z := by
  simp only [toricAnalyticNormalizeFrame, Pi.add_apply, smul_add]

theorem toricAnalyticNormalizeFrame_sub (d : InvariantDivisor) (i : MaximalChart)
    (f g : V → ℂ) (z : V) :
    toricAnalyticNormalizeFrame d i (f - g) z =
      toricAnalyticNormalizeFrame d i f z - toricAnalyticNormalizeFrame d i g z := by
  simp only [toricAnalyticNormalizeFrame, Pi.sub_apply, smul_sub]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Agreement in the common Laurent frame implies equality of the local holomorphic sections. -/
theorem toricAnalyticFrame_eqOn_of_normalize_eq (d : InvariantDivisor) (i : MaximalChart)
    (J : Finset MaximalChart) {f g : V → ℂ}
    (hf : DifferentiableOn ℂ f (puncturedCoordinates (toricCechPuncturedCoordinates i J)))
    (hg : DifferentiableOn ℂ g (puncturedCoordinates (toricCechPuncturedCoordinates i J)))
    (h : EqOn (toricAnalyticNormalizeFrame d i f) (toricAnalyticNormalizeFrame d i g) torus) :
    EqOn f g (puncturedCoordinates (toricCechPuncturedCoordinates i J)) := by
  have hDense : Dense torus := by
    simpa [puncturedCoordinates, Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  apply continuousOn_eqOn_of_dense hDense (isOpen_puncturedCoordinates _) hf.continuousOn hg.continuousOn
  intro x hx
  have hX (t : Fin 3) := hx.2 t (Finset.mem_univ t)
  let z := toricMonomialMap (toricVertexChangeExponents i 0) x
  have hz : z ∈ torus := fun t _ => toricVertexMonomialChange_ne_zero i 0 hX t
  have hPoint := (toricComplexVertexMap_monomial_change 0 i z (fun t => hz t (Finset.mem_univ t))).trans
    (toricComplexVertexMap_monomial_change i 0 x hX)
  have hBack := (toricComplexVertexMap_openEmbedding i).injective hPoint
  have he := h hz
  unfold toricAnalyticNormalizeFrame at he
  rw [hBack] at he
  simp only [smul_eq_mul] at he
  apply mul_left_cancel₀ _ he
  unfold toricLaurentMonomial
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hX 0)) (zpow_ne_zero _ (hX 1)))
    (zpow_ne_zero _ (hX 2))

/-- The scalar coboundary of a Čech zero-cochain in the frame of the first chart. -/
def toricAnalyticFrameCechDZero (d : InvariantDivisor) (f : MaximalChart → V → ℂ)
    (i j : MaximalChart) : V → ℂ :=
  toricAnalyticTransportFrame d i j (f j) - f i

/-- The scalar coboundary of an edge cochain in the frame of the first chart. -/
def toricAnalyticFrameCechDOne (d : InvariantDivisor) (a : MaximalChart → MaximalChart → V → ℂ)
    (i j l : MaximalChart) : V → ℂ :=
  toricAnalyticTransportFrame d i j (a j l) - a i l + a i j

theorem toricAnalyticFrameCechDZero_differentiableOn
    (d : InvariantDivisor) (f : MaximalChart → V → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (i j : MaximalChart) :
    DifferentiableOn ℂ (toricAnalyticFrameCechDZero d f i j)
      (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j})) :=
  (toricAnalyticTransportFrame_differentiableOn d i j {i, j} (by simp)
    (hf j).differentiableOn).sub (hf i).differentiableOn

set_option backward.isDefEq.respectTransparency false in
theorem toricAnalyticFrameCechDOne_differentiableOn (d : InvariantDivisor)
    (a : MaximalChart → MaximalChart → V → ℂ)
    (ha : ∀ i j, DifferentiableOn ℂ (a i j)
      (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j})))
    (i j l : MaximalChart) :
    DifferentiableOn ℂ (toricAnalyticFrameCechDOne d a i j l)
      (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j, l})) :=
  ((toricAnalyticTransportFrame_differentiableOn d i j {i, j, l} (by simp)
    ((ha j l).mono (toricCechPuncturedCoordinates_mono j (by simp)))).sub
    ((ha i l).mono (toricCechPuncturedCoordinates_mono i (by simp)))).add
    ((ha i j).mono (toricCechPuncturedCoordinates_mono i (by simp)))

theorem toricAnalyticNormalizeFrame_cechDZero (d : InvariantDivisor)
    (f : MaximalChart → V → ℂ) (i j : MaximalChart) (z : V) (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame d i (toricAnalyticFrameCechDZero d f i j) z =
      toricAnalyticNormalizeFrame d j (f j) z - toricAnalyticNormalizeFrame d i (f i) z := by
  rw [toricAnalyticFrameCechDZero, toricAnalyticNormalizeFrame_sub, toricAnalyticNormalizeFrame_transport _ _ _ _ _ hz]

theorem toricAnalyticNormalizeFrame_cechDOne (d : InvariantDivisor)
    (a : MaximalChart → MaximalChart → V → ℂ) (i j l : MaximalChart) (z : V) (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame d i (toricAnalyticFrameCechDOne d a i j l) z =
      toricAnalyticNormalizeFrame d j (a j l) z - toricAnalyticNormalizeFrame d i (a i l) z +
        toricAnalyticNormalizeFrame d i (a i j) z := by
  rw [toricAnalyticFrameCechDOne, toricAnalyticNormalizeFrame_add, toricAnalyticNormalizeFrame_sub,
    toricAnalyticNormalizeFrame_transport _ _ _ _ _ hz]

end

end Uniruledness.AbelianCover
