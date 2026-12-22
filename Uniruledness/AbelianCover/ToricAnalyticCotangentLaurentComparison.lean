import Uniruledness.AbelianCover.ToricAnalyticRegularLaurentCech
import Uniruledness.AbelianCover.ToricCotangentConstantWeight

/-!
# Algebraic representatives of regular analytic toric cotangent cocycles
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩

/-- A twisted regular analytic toric cotangent cocycle is represented
by regular algebraic covectors on the same affine cover. In the common
torus frame the representative has just its constant Laurent weight. -/
theorem toricAnalyticRegularCotangentCech_exists_algebraic
    (k : ℤ) (hk : 0 ≤ k) (b : MaximalChart → MaximalChart → V → V)
    (hb : ∀ i j, toricAnalyticRegularLogCoefficients toricAnalyticLogRay i {i, j} (b i j))
    (hClosed : ∀ i j l, EqOn (toricAnalyticNormalizeFrame (twist k) i (b i l))
      (toricAnalyticNormalizeFrame (twist k) i (b i j) + toricAnalyticNormalizeFrame (twist k) j (b j l)) torus) :
    ∃ (ω : ToricCotangentCechOne ℂ) (c : MaximalChart → MaximalChart → V) (p : MaximalChart → V → V),
      toricRegularCotangentCechDOne ℂ (twist k) ω = 0 ∧
      (∀ i j t, sectionOnTorus ℂ (twist k) i (cechCommonRays {i, j})
        (toricRegularCotangentFrameOne ℂ ω t i j) = AddMonoidAlgebra.single 0 (c i j t)) ∧
      (∀ i, toricAnalyticRegularLogCoefficients toricAnalyticLogRay i {i} (p i)) ∧
      ∀ i j z, z ∈ torus →
        toricAnalyticNormalizeFrame (twist k) i (b i j) z =
          c i j + (toricAnalyticNormalizeFrame (twist k) j (p j) z -
            toricAnalyticNormalizeFrame (twist k) i (p i) z) := by
  obtain ⟨c, p, hc, hs, hr, hp, hEq⟩ :=
    toricAnalyticRegularLaurentCech_reduce_to_zero toricAnalyticLogRay k hk b hb hClosed
  obtain ⟨ω, hω, hConst⟩ := exists_toricCotangentCechOne_constantWeight (twist k) c hc hs hr
  exact ⟨ω, c, p, hω, hConst, hp, hEq⟩

end

end Uniruledness.AbelianCover
