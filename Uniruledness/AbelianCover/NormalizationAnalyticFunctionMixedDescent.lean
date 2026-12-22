import Uniruledness.AbelianCover.NormalizationAnalyticFunctionDeck
import Uniruledness.AbelianCover.NormalizationComplexScalarCharacter
import Uniruledness.AbelianCover.NormalizationMixedCubicPolydisc

/-!
# Simultaneous analytic descent of a scalar deck character
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

/-- An actual holomorphic function expressed in a specified analytic
normalization chart. -/
abbrev normalizationAnalyticFunctionInChart (A : NormalizationComplexAnalyticChart) (U : Opens Z)
    (b : holomorphicFunctions c U) :=
  holomorphicFunctionInChart (fun _ : Unit => A.chart) U b.val ()

/-- The scalar function is holomorphic in every compatible local
chart of the normalization. -/
theorem normalizationAnalyticFunctionInChart_differentiableOn
    (A : NormalizationComplexAnalyticChart) (U : Opens Z) (b : holomorphicFunctions c U) :
    DifferentiableOn ℂ (normalizationAnalyticFunctionInChart A U b)
      (holomorphicCotangentExtraChartDomain A.chart U) :=
  holomorphicFunctionInChart_differentiableOn_of_compatible c
    (fun p => ⟨p, (normalizationComplexPoint_has_analyticChart p).choose_spec⟩) A.chart
    (fun i x hx => A.transition_analyticAt (normalizationComplexPoint_has_analyticChart i).choose x hx.1 hx.2)
    U b

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar character in the local chart has the prescribed
coordinate weight under each branch rotation. -/
theorem normalizationAnalyticFunctionCharacter_inertiaWeight
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicFunctions c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (A : NormalizationComplexAnalyticChart) (j k : Fin 3) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U))
    (hInertia : ∀ μ : rootsOfUnity 3 ℂ,
      let g := normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ
      g • A.chart.symm x ∈ A.chart.source ∧
        A.chart (g • A.chart.symm x) = Function.update x j (μ.val * x j)) :
    let d := normalizationAnalyticFunctionInChart A (f.frameHom U) b
    d (Function.update x j (ξ ^ (k : ℕ) * x j)) =
      ξ ^ ((k : ℕ) * (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)) * d x := by
  let t : ZMod 3 := (k : ℕ)
  have ht : t.val = (k : ℕ) := by simp [t, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  let e := complexCubeRootParameterOfPrimitive hξ
  let μ := (e t).toMul
  let ℓ := A.radicalOrder j.castSucc
  let g := normalizationComplexBranchMultiplier ℓ μ
  let E := normalizationComplexDeckCharacterEquiv e
  let d := E (Additive.ofMul g)
  have hG := hInertia μ
  have hg' : (E.symm d).toMul = g := congrArg Additive.toMul (E.symm_apply_apply (Additive.ofMul g))
  have hb := hEigen d
  change normalizationAnalyticFunctionDeckPullback (E.symm d).toMul U b = cubicDeckWeight ξ a d • b at hb
  rw [hg', cubicDeckWeight_branchMultiplier hξ a ℓ t, ht] at hb
  have hRot : A.chart (g • A.chart.symm x) = Function.update x j (ξ ^ (k : ℕ) * x j) := by
    rw [hG.2, complexCubeRootParameterOfPrimitive_value hξ t, ht]
  have hU : g • A.chart.symm x ∈ f.frameHom U := normalizationDeck_mapsTo_toricPreimage g U hx.2
  let y := Function.update x j (ξ ^ (k : ℕ) * x j)
  have hInv : A.chart.symm y = g • A.chart.symm x := by
    change A.chart.symm (Function.update x j (ξ ^ (k : ℕ) * x j)) = _
    rw [← hRot, A.chart.left_inv hG.1]
  have hy : y ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U) := by
    constructor
    · change Function.update x j (ξ ^ (k : ℕ) * x j) ∈ A.chart.target
      rw [← hRot]
      exact A.chart.map_source hG.1
    · change A.chart.symm y ∈ f.frameHom U
      rw [hInv]
      exact hU
  change normalizationAnalyticFunctionInChart A (f.frameHom U) b y =
    ξ ^ ((k : ℕ) * (cubicBranchWeight a ℓ : ℕ)) * normalizationAnalyticFunctionInChart A (f.frameHom U) b x
  unfold normalizationAnalyticFunctionInChart
  rw [holomorphicFunctionInChart_apply (fun _ : Unit => A.chart) b.val () y hy,
    holomorphicFunctionInChart_apply (fun _ : Unit => A.chart) b.val () x hx]
  have h := congrArg (fun b₀ : holomorphicFunctions c (f.frameHom U) => b₀.val ⟨A.chart.symm x, hx.2⟩) hb
  change b.val ⟨g • A.chart.symm x, hU⟩ =
    ξ ^ ((k : ℕ) * (cubicBranchWeight a ℓ : ℕ)) * b.val ⟨A.chart.symm x, hx.2⟩ at h
  exact (congrArg b.val (Subtype.ext hInv)).trans h

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- At any point of the actual normalization, an analytic scalar
character is a product of the active cubic-coordinate powers and a
holomorphic coefficient in the local base coordinates. -/
theorem normalizationAnalyticFunctionCharacter_mixedDescent
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicFunctions c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (q : Z) (hqU : q ∈ f.frameHom U) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart)
      (r : ℝ) (g : V → ℂ), q ∈ A.chart.source ∧ 0 < r ∧
      let x₀ := A.chart q
      let p := (A.decode x₀).1
      let s := fun _ : Fin 3 => r / 2
      (p ∈ e.source ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)) ∧
      (∀ j ∈ B, x₀ j = 0) ∧
      DifferentiableOn ℂ g (complexCoordinatePolydisc x₀
        (mixedCubicPolydiscRadii B (fun j => s j ^ 3) (fun _ => r))) ∧
      ∀ x ∈ complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B s (fun _ => r)),
        x ∈ A.chart.target ∧ A.chart.symm x ∈ f.frameHom U ∧ (A.decode x).1 ∈ e.source ∧
        normalizationAnalyticFunctionInChart A (f.frameHom U) b x =
          (∏ j ∈ B, x j ^ (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)) * g (e (A.decode x).1) := by
  obtain ⟨B, e, A, r, hq, hr, _, he, hC, hD, hI⟩ :=
    normalizationComplexPoint_has_mixedCubicPolydisc q (f.frameHom U) hqU
  let x₀ := A.chart q
  let F := normalizationAnalyticFunctionInChart A (f.frameHom U) b
  have hF : DifferentiableOn ℂ F (complexCoordinatePolydisc x₀ (fun _ => r)) :=
    (normalizationAnalyticFunctionInChart_differentiableOn A (f.frameHom U) b).mono
      (fun _ hx => ⟨(hD _ hx).1, (hD _ hx).2.1⟩)
  have hW (j : Fin 3) (hj : j ∈ B) (k : Fin 3) (x : V)
      (hx : x ∈ complexCoordinatePolydisc x₀ (fun _ => r)) :
      F (Function.update x j (ξ ^ (k : ℕ) * x j)) =
        ξ ^ ((k : ℕ) * (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)) * F x :=
    normalizationAnalyticFunctionCharacter_inertiaWeight hξ a U b hEigen A j k x
      ⟨(hD x hx).1, (hD x hx).2.1⟩ (fun μ => hI j hj μ x hx)
  have hs (j : Fin 3) (_ : j ∈ B) : 0 < r / 2 ∧ r / 2 < r := by constructor <;> linarith
  obtain ⟨g, hg, hG⟩ := mixedCubicPolydisc_weightedDescent hξ B
    (fun j => cubicBranchWeight a (A.radicalOrder j.castSucc)) x₀
      (fun _ => r / 2) (fun _ => r) hC hs F hF hW
  refine ⟨B, e, A, r, g, hq, hr, he, hC, hg, fun x hx => ?_⟩
  have hx' : x ∈ complexCoordinatePolydisc x₀ (fun _ => r) := by
    intro j
    have h := hx j
    by_cases hj : j ∈ B
    · have h' : x j ∈ Metric.ball (x₀ j) (r / 2) := by
        simpa [mixedCubicPolydiscRadii, hj] using h
      exact Metric.ball_subset_ball (hs j hj).2.le h'
    · simpa [mixedCubicPolydiscRadii, hj] using h
  obtain ⟨hA, hu, hS, hEq⟩ := hD x hx'
  exact ⟨hA, hu, hS, by rw [hEq]; exact (hG x hx).symm⟩

end

end Uniruledness.AbelianCover
