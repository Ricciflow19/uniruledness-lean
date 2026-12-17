import Uniruledness.AbelianCover.DenseHolomorphicExtension
import Uniruledness.AbelianCover.NormalizationAllFiberOrbits
import Uniruledness.AbelianCover.NormalizationAnalyticCharacterFrameDeck
import Uniruledness.AbelianCover.NormalizationAnalyticFunctionVertexQuotient

/-!
# Analytic scalar character coefficients on a whole toric vertex
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace
open Uniruledness.AppendixA

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

private theorem mem_projectionOpen {U : Opens Y} {q : Z} {y : Y}
    (hq : normalizationComplexProjection q = y) (hy : y ∈ U) : q ∈ f.frameHom U := by
  change normalizationComplexProjection q ∈ U
  rw [hq]
  exact hy

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem characterFrame_identity_of_fiber
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicFunctions c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (i : MaximalChart) (z : V) {q r : Z}
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hr : normalizationComplexProjection r = toricComplexVertexMap i z)
    (hqU : q ∈ f.frameHom U) (hrU : r ∈ f.frameHom U) (s : ℂ)
    (h : b.val ⟨q, hqU⟩ = normalizationVertexCharacterFrameValue i z q hq a * s) :
    b.val ⟨r, hrU⟩ = normalizationVertexCharacterFrameValue i z r hr a * s := by
  obtain ⟨σ, hσ⟩ := normalizationComplexProjection_fiber_deck_smul (hq.trans hr.symm)
  subst r
  let E := normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)
  let g := E (Additive.ofMul σ)
  have hσ' : (E.symm g).toMul = σ := congrArg Additive.toMul (E.symm_apply_apply (Additive.ofMul σ))
  have hb := hEigen g
  change normalizationAnalyticFunctionDeckPullback (E.symm g).toMul U b = cubicDeckWeight ξ a g • b at hb
  rw [hσ'] at hb
  have hVal := congrArg (fun b₀ : holomorphicFunctions c (f.frameHom U) => b₀.val ⟨q, hqU⟩) hb
  change b.val ⟨σ • q, hrU⟩ = cubicDeckWeight ξ a g * b.val ⟨q, hqU⟩ at hVal
  have he := normalizationVertexCharacterFrameValue_eigen hξ i z q hq a g
  dsimp only at he
  change normalizationVertexCharacterFrameValue i z ((E.symm g).toMul • q) _ a = _ at he
  rw [hσ'] at he
  rw [hVal, h, he, mul_assoc]

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- On the part of a toric vertex in an open base set, every analytic
scalar character has a holomorphic coefficient in the vertex frame,
including over the branch divisors. -/
theorem normalizationAnalyticFunctionCharacter_exists_vertexCoefficient
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicFunctions c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (i : MaximalChart) :
    ∃ g : V → ℂ, DifferentiableOn ℂ g (toricComplexVertexMap i ⁻¹' (U : Set Y)) ∧
      ∀ z (hz : toricComplexVertexMap i z ∈ U) (q : Z)
        (hq : normalizationComplexProjection q = toricComplexVertexMap i z),
        b.val ⟨q, mem_projectionOpen hq hz⟩ = normalizationVertexCharacterFrameValue i z q hq a * g z := by
  classical
  let W := toricComplexVertexMap i ⁻¹' (U : Set Y)
  let D := toricComplexVertexMap i ⁻¹' toricComplexBranchComplement
  have hD : Dense D := toricComplexBranchComplement_dense.preimage (toricComplexVertexMap_openEmbedding i).isOpenMap
  choose q hq using fun z : V => normalizationComplexProjection_surjective (toricComplexVertexMap i z)
  let F (z : V) := if hz : z ∈ W then
    b.val ⟨q z, mem_projectionOpen (hq z) hz⟩ / normalizationVertexCharacterFrameValue i z (q z) (hq z) a
      else 0
  have hLocal (z : V) (hz : z ∈ W) :
      ∃ (V₀ : Set V) (g : V → ℂ), IsOpen V₀ ∧ z ∈ V₀ ∧ V₀ ⊆ W ∧ DifferentiableOn ℂ g V₀ ∧
        (EqOn g F (V₀ ∩ D)) ∧
        ∀ w ∈ V₀, ∀ (r : Z) (hr : normalizationComplexProjection r = toricComplexVertexMap i w)
          (hrU : r ∈ f.frameHom U),
          b.val ⟨r, hrU⟩ = normalizationVertexCharacterFrameValue i w r hr a * g w := by
    obtain ⟨V₀, g, hV, hzV, hVW, hg, hEq⟩ := normalizationAnalyticFunctionCharacter_vertexQuotient_local
      hξ a U b hEigen i z (q z) (hq z) (mem_projectionOpen (hq z) hz)
    have hEqAll (w : V) (hw : w ∈ V₀) (r : Z) (hr : normalizationComplexProjection r = toricComplexVertexMap i w)
        (hrU : r ∈ f.frameHom U) :
        b.val ⟨r, hrU⟩ = normalizationVertexCharacterFrameValue i w r hr a * g w := by
      obtain ⟨s, hs, hsU, hsEq⟩ := hEq w hw
      exact characterFrame_identity_of_fiber hξ a U b hEigen i w hs hr hsU hrU (g w) hsEq
    refine ⟨V₀, g, hV, hzV, hVW, hg, ?_, hEqAll⟩
    intro w hw
    have hwW : w ∈ W := hVW hw.1
    have h₀ := hEqAll w hw.1 (q w) (hq w) (mem_projectionOpen (hq w) hwW)
    have hn := normalizationVertexCharacterFrameValue_ne_zero i w (q w) (hq w) hw.2 a
    rw [show F w = _ from dite_eq_left hwW, h₀]
    exact (mul_div_cancel_left₀ _ hn).symm
  obtain ⟨g, hg, hgEq⟩ := exists_holomorphic_extension_of_local_dense_extensions hD F
    (fun z hz => by
      obtain ⟨V₀, h, hV, hzV, hVW, hh, hhEq, _⟩ := hLocal z hz
      exact ⟨V₀, h, hV, hzV, hVW, hh, hhEq⟩)
  refine ⟨g, hg, fun z hz r hr => ?_⟩
  obtain ⟨V₀, h, hV, hzV, hVW, hh, hhEq, hId⟩ := hLocal z hz
  have hAd : EqOn h g V₀ := continuousOn_eqOn_of_dense hD hV hh.continuousOn
    (hg.continuousOn.mono hVW) (fun y hy => (hhEq hy).trans (hgEq ⟨hVW hy.1, hy.2⟩).symm)
  rw [← hAd hzV]
  exact hId z hzV r hr (mem_projectionOpen hr hz)

end

end Uniruledness.AbelianCover
