import Uniruledness.AbelianCover.MixedCubicCotangentCoefficients
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentBranchWeight

/-!
# Simultaneous descent of an actual cotangent character
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Descend the weighted coefficients in a fixed mixed cubic chart and polydisc. -/
theorem NormalizationComplexAnalyticChart.cotangentCharacter_mixedDescent
    (A : NormalizationComplexAnalyticChart)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
    (hScale : MixedCubicEncodeEquivariant B A.encode) (q : Z) (r : ℝ) (hr : 0 < r)
    (hC : ∀ j ∈ B, A.chart q j = 0)
    (hD : ∀ v ∈ complexCoordinatePolydisc (A.chart q) (fun _ => r),
      v ∈ A.chart.target ∧ A.chart.symm v ∈ f.frameHom U ∧
        (A.decode v).1 ∈ e.source ∧ e (A.decode v).1 = mixedCubicBaseCoordinates B v)
    (hI : ∀ j ∈ B, ∀ (μ : rootsOfUnity 3 ℂ), ∀ v ∈ complexCoordinatePolydisc (A.chart q) (fun _ => r),
      let g := normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ
      g • A.chart.symm v ∈ A.chart.source ∧
        A.chart (g • A.chart.symm v) = Function.update v j (μ.val * v j)) :
    let x₀ := A.chart q
    let s := fun _ : Fin 3 => r / 2
    let w := fun j : Fin 3 => cubicBranchWeight a (A.radicalOrder j.castSucc)
    ∃ g : Fin 3 → V → ℂ,
      (∀ i, DifferentiableOn ℂ (g i) (complexCoordinatePolydisc x₀
        (mixedCubicPolydiscRadii B (fun j => s j ^ 3) (fun _ => r)))) ∧
      ∀ x ∈ complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B s (fun _ => r)),
        x ∈ A.chart.target ∧ A.chart.symm x ∈ f.frameHom U ∧ (A.decode x).1 ∈ e.source ∧
        ∀ i, normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) b x (Pi.single i 1) =
          (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight w i j : ℕ)) * g i (e (A.decode x).1) := by
  let x₀ := A.chart q
  let Ω := normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) b
  let w (j : Fin 3) := cubicBranchWeight a (A.radicalOrder j.castSucc)
  have hΩ : DifferentiableOn ℂ Ω (complexCoordinatePolydisc x₀ (fun _ => r)) :=
    (normalizationAnalyticCotangentChartCoordinates_differentiableOn A (f.frameHom U) b).mono
      (fun _ hx => ⟨(hD _ hx).1, (hD _ hx).2.1⟩)
  have hW (j : Fin 3) (hj : j ∈ B) (k : Fin 3) (x : V)
      (hx : x ∈ complexCoordinatePolydisc x₀ (fun _ => r)) :
      (Ω (Function.update x j (ξ ^ (k : ℕ) * x j))).comp (cubicSingleCoordinateRotation j (ξ ^ (k : ℕ))) =
        ξ ^ ((k : ℕ) * (w j : ℕ)) • Ω x := by
    let t : ZMod 3 := (k : ℕ)
    have ht : t.val = (k : ℕ) := by simp [t, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
    let μ := (complexCubeRootParameterOfPrimitive hξ t).toMul
    have h := normalizationAnalyticCotangentCharacter_branchChart_weight hξ a U b hEigen A B hScale
      hj t x ⟨(hD x hx).1, (hD x hx).2.1⟩ (hI j hj μ x hx).1
    dsimp only at h
    rw [ht, cubicSingleCoordinateRotation_apply_update] at h
    exact h
  have hs (j : Fin 3) (_ : j ∈ B) : 0 < r / 2 ∧ r / 2 < r := by constructor <;> linarith
  obtain ⟨g, hg, hG⟩ := mixedCubicCotangentPolydisc_weightedDescent hξ B w x₀
    (fun _ => r / 2) (fun _ => r) hC hs Ω hΩ hW
  refine ⟨g, hg, fun x hx => ?_⟩
  have hx' : x ∈ complexCoordinatePolydisc x₀ (fun _ => r) := by
    intro j
    have h := hx j
    by_cases hj : j ∈ B
    · have h' : x j ∈ Metric.ball (x₀ j) (r / 2) := by
        simpa [mixedCubicPolydiscRadii, hj] using h
      exact Metric.ball_subset_ball (hs j hj).2.le h'
    · simpa [mixedCubicPolydiscRadii, hj] using h
  obtain ⟨hA, hu, hS, hEq⟩ := hD x hx'
  exact ⟨hA, hu, hS, fun i => by rw [hEq]; exact hG x hx i⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chart coefficients of an actual analytic cotangent character
descend jointly in all the ramified coordinates. In each coefficient,
the active normal coordinate carries the lowered cubic weight. -/
theorem normalizationAnalyticCotangentCharacter_mixedDescent
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (q : Z) (hqU : q ∈ f.frameHom U) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart)
      (r : ℝ) (g : Fin 3 → V → ℂ), q ∈ A.chart.source ∧ 0 < r ∧
      let x₀ := A.chart q
      let p := (A.decode x₀).1
      let s := fun _ : Fin 3 => r / 2
      let w := fun j : Fin 3 => cubicBranchWeight a (A.radicalOrder j.castSucc)
      (p ∈ e.source ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)) ∧
      (∀ j ∈ B, x₀ j = 0) ∧
      (∀ i, DifferentiableOn ℂ (g i) (complexCoordinatePolydisc x₀
        (mixedCubicPolydiscRadii B (fun j => s j ^ 3) (fun _ => r)))) ∧
      ∀ x ∈ complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B s (fun _ => r)),
        x ∈ A.chart.target ∧ A.chart.symm x ∈ f.frameHom U ∧ (A.decode x).1 ∈ e.source ∧
        ∀ i, normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) b x (Pi.single i 1) =
          (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight w i j : ℕ)) * g i (e (A.decode x).1) := by
  obtain ⟨B, e, A, r, hq, hr, hScale, he, hC, hD, hI⟩ :=
    normalizationComplexPoint_has_mixedCubicPolydisc q (f.frameHom U) hqU
  obtain ⟨g, hg, hEq⟩ := A.cotangentCharacter_mixedDescent hξ a U b hEigen B e hScale q r hr hC hD hI
  exact ⟨B, e, A, r, g, hq, hr, he, hC, hg, hEq⟩

end

end Uniruledness.AbelianCover
