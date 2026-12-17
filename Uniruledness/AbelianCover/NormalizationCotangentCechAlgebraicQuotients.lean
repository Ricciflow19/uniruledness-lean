import Uniruledness.AbelianCover.NormalizationCotangentCechQuotients
import Uniruledness.AbelianCover.ToricRegularCovectorCechComparison

/-!
# Algebraic representatives of the base quotients of analytic characters
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev U := toricAnalyticVertexOpen
private abbrev twist (a : CoverCharacter) := liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For each actual analytic character cocycle, the regular part of
its quotient has a constant Laurent representative by regular
algebraic toric covectors on the same cover. -/
theorem normalizationAnalyticCotangentCharacterCech_exists_algebraic_quotient
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (ω : ModulePresheafCechOne P U)
    (hClosed : modulePresheafCechDifferentialOne P U ω = 0)
    (hEigen : ∀ i j g,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op (({i, j} : Finset MaximalChart).inf U)) (ω i j) = cubicDeckWeight ξ a g • ω i j) :
    ∃ (η v : MaximalChart → MaximalChart → V → Ω) (u : MaximalChart → Fin 4 → V → ℂ)
      (p : MaximalChart → V → Ω) (q : ToricCotangentCechOne ℂ) (C : MaximalChart → MaximalChart → V),
      (∀ i j, IsUnramifiedVertexCotangentQuotient i a (({i, j} : Finset MaximalChart).inf U) (ω i j) (η i j)) ∧
      (∀ i b, Differentiable ℂ (u i b)) ∧
      (∀ i b, cubicBranchWeight a b = 0 → u i b = 0) ∧
      (∀ i, Differentiable ℂ (p i)) ∧
      toricRegularCotangentCechDOne ℂ (twist a) q = 0 ∧
      (∀ i j t, sectionOnTorus ℂ (twist a) i (cechCommonRays {i, j})
        (toricRegularCotangentFrameOne ℂ q t i j) = AddMonoidAlgebra.single 0 (C i j t)) ∧
      (∀ i j, EqOn (η i j)
        (v i j + toricAnalyticCovectorCechDZero (twist a) (fun i => toricAnalyticLogCovectorOfResidues i (u i)) i j)
        (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i)) ∧
      ∀ i j z, z ∈ torus →
        toricAnalyticNormalizeFrame (twist a) i (fun x => toricAnalyticCovectorLogVector i x (v i j x)) z =
          C i j + (toricAnalyticNormalizeFrame (twist a) j (fun x => toricAnalyticCovectorLogVector j x (p j x)) z -
            toricAnalyticNormalizeFrame (twist a) i (fun x => toricAnalyticCovectorLogVector i x (p i x)) z) := by
  obtain ⟨η, v, u, hη, hu, hU, hv, hC, hE⟩ :=
    normalizationAnalyticCotangentCharacterCech_exists_regular_quotient hξ a ω hClosed hEigen
  obtain ⟨q, C, p, hq, hConst, hp, hEq⟩ :=
    toricRegularCovectorCech_exists_algebraic (characterDegree a : ℤ) (Int.natCast_nonneg _) v hv hC
  exact ⟨η, v, u, p, q, C, hη, hu, hU, hp, hq, hConst, hE, hEq⟩

end

end Uniruledness.AbelianCover
