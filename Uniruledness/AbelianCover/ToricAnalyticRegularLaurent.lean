import Uniruledness.AbelianCover.ToricAnalyticRayCoordinate
import Uniruledness.AbelianCover.ToricAnalyticFrameCech
import Uniruledness.AbelianCover.ToricLaurentLinearMap
import Uniruledness.AbelianCover.NegativeHAnalyticFrameLaurent

/-!
# Regularity of analytic logarithmic coefficient vectors
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- In a logarithmic basis the contraction with the ray of a regular
one-form is divisible by the corresponding vertex coordinate. -/
def toricAnalyticRegularLogCoefficients (residue : Fin 6 → E →L[ℂ] ℂ)
    (i : MaximalChart) (J : Finset MaximalChart) (f : V → E) : Prop :=
  DifferentiableOn ℂ f (overlap i J) ∧ ∀ t : Fin 3,
    ∃ g : V → ℂ, DifferentiableOn ℂ g (overlap i J) ∧
      EqOn (residue (chartFacet i t) ∘ f) ((fun x : V => x t) * g) (overlap i J)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- At a boundary of an overlap, the projected coefficient has no
exponent-zero term when the logarithmic coefficient is regular. -/
theorem toricAnalyticRegularLogCoefficients_zero_residue
    (residue : Fin 6 → E →L[ℂ] ℂ) (d : InvariantDivisor) (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) {f : V → E}
    (hf : toricAnalyticRegularLogCoefficients residue i J f)
    (m : Ray) (a : Fin 6) (ha : a ∈ cechCommonRays J)
    (hOrder : rayPairing a (toricLaurentExponent m) + d a = 0) :
    residue a (toricLaurentCoefficient (toricAnalyticNormalizeFrame d i f)
      (toricLaurentChartExponentEquiv 0 m)) = 0 := by
  have hA := mem_cechCommonRays.mp ha i hi
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
  let L := residue (chartFacet i t)
  let D := d - boundaryDivisor (chartFacet i t)
  let O := toricLaurentChartExponentEquiv 0
  obtain ⟨g, hg, hDiv⟩ := hf.2 t
  have hTor : torus ⊆ overlap i J := fun _ hz j _ => hz j (Finset.mem_univ _)
  have hF := toricAnalyticNormalizeFrame_differentiableOn d i (hf.1.mono hTor)
  have he : EqOn (L ∘ toricAnalyticNormalizeFrame d i f) (toricAnalyticNormalizeFrame D i g) torus := by
    intro z hz
    rw [Function.comp_apply, ← toricAnalyticNormalizeFrame_map d i L f z]
    let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
    let n := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i))
    have hx : x ∈ overlap i J := fun j _ =>
      toricVertexMonomialChange_ne_zero 0 i (fun u => hz u (Finset.mem_univ _)) j
    exact (congrArg (fun u : ℂ => toricLaurentMonomial x n • u) (hDiv hx)).trans
      (toricAnalyticNormalizeFrame_mul_rayCoordinate d i t g z hz)
  change L (toricLaurentCoefficient _ (O m)) = 0
  rw [← toricLaurentCoefficient_map hF L (O m), toricLaurentCoefficient_congr_torus he]
  by_contra h
  have hN := toricLaurent_normalizeFrame_support D J hi hg m h _ ha
  change 0 ≤ rayPairing (chartFacet i t) (toricLaurentExponent m) +
    (d (chartFacet i t) - boundaryDivisor (chartFacet i t) (chartFacet i t)) at hN
  simp only [boundaryDivisor, if_true] at hN
  omega

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Laurent series with the support and residue conditions of regular
cotangent coefficients assemble to a regular holomorphic one-form. -/
theorem toricAnalyticRegularLogCoefficients_laurentFrameSection
    (residue : Fin 6 → E →L[ℂ] ℂ) (d : InvariantDivisor) (i : MaximalChart)
    (J : Finset MaximalChart) (hi : i ∈ J) {c : Ray → E}
    (hc : ToricLaurentNormallySummable (c ∘ (toricLaurentChartExponentEquiv 0).symm))
    (hSupport : ∀ m, c m ≠ 0 → ∀ a ∈ cechCommonRays J, 0 ≤ rayPairing a (toricLaurentExponent m) + d a)
    (hResidue : ∀ m a, a ∈ cechCommonRays J → rayPairing a (toricLaurentExponent m) + d a = 0 →
      residue a (c m) = 0) :
    toricAnalyticRegularLogCoefficients residue i J (toricAnalyticLaurentFrameSection d i c) := by
  let f := toricAnalyticLaurentFrameSection d i c
  have hF := toricAnalyticLaurentFrameSection_differentiableOn d J i hc hSupport
  refine ⟨hF, fun t => ?_⟩
  let L := residue (chartFacet i t)
  let D := d - boundaryDivisor (chartFacet i t)
  let g := toricAnalyticLaurentFrameSection D i (L ∘ c)
  have hL : ToricLaurentNormallySummable ((L ∘ c) ∘ (toricLaurentChartExponentEquiv 0).symm) :=
    hc.map L
  have hG : DifferentiableOn ℂ g (overlap i J) := by
    apply toricAnalyticLaurentFrameSection_differentiableOn D J i hL
    intro m hm a ha
    have hNe : c m ≠ 0 := fun h => hm (by simp [h])
    have hn := hSupport m hNe a ha
    change 0 ≤ rayPairing a (toricLaurentExponent m) +
      (d a - (if chartFacet i t = a then 1 else 0))
    split
    · next h =>
        subst a
        have hPos : rayPairing (chartFacet i t) (toricLaurentExponent m) + d (chartFacet i t) ≠ 0 :=
          fun h0 => hm (hResidue m _ ha h0)
        omega
    · omega
  refine ⟨g, hG, ?_⟩
  apply toricAnalyticFrame_eqOn_of_normalize_eq d i J
    (L.differentiable.comp_differentiableOn hF)
    ((ContinuousLinearMap.proj t : V →L[ℂ] ℂ).differentiable.differentiableOn.mul hG)
  intro z hz
  change toricAnalyticNormalizeFrame d i (L ∘ f) z =
    toricAnalyticNormalizeFrame d i ((fun x : V => x t) * g) z
  rw [toricAnalyticNormalizeFrame_map d i L f z, toricAnalyticNormalizeFrame_mul_rayCoordinate _ _ _ _ _ hz]
  have hS := (hc.summable_at hz).hasSum.mapL L
  rw [show f = toricAnalyticLaurentFrameSection d i c from rfl,
    toricAnalyticNormalizeFrame_laurentFrameSection d i hc hz,
    show g = toricAnalyticLaurentFrameSection D i (L ∘ c) from rfl,
    toricAnalyticNormalizeFrame_laurentFrameSection D i hL hz]
  simpa only [Function.comp_apply, map_smul] using hS.tsum_eq.symm

end

end Uniruledness.AbelianCover
