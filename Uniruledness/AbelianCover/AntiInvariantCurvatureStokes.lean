import Uniruledness.AbelianCover.AntiInvariantCurvatureDecomposition
import Uniruledness.AbelianCover.AntiInvariantTwoFormWedge
import Uniruledness.AbelianCover.AtlasCurvatureSquarePositivity
import Uniruledness.AbelianCover.AtlasDeRhamMixedCurvaturePairing
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamRestriction
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# Stokes' theorem eliminates an anti-invariant representative of a (1,1) class
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

variable {M K J : Type} [TopologicalSpace M] [CompactSpace M] [Fintype J]
variable {c : K → OpenPartialHomeomorph M V}

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed real (1,1) form is exact if it is cohomologous to a closed
anti-invariant form with positive square density wherever it is nonzero. -/
theorem oneOneChartForm_exact_of_antiInvariantRepresentative {μ : Measure V} [IsAddHaarMeasure μ]
    (b : Module.Basis (Fin 6) ℝ V) (s : J → K) (w : J → M → ℝ)
    (hwNonneg : ∀ i q, 0 ≤ w i q) (hwOne : ∀ q, ∑ i, w i q = 1)
    (hwSupp : ∀ i, tsupport (w i) ⊆ (c (s i)).source)
    (hwSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => w j ((c (s i)).symm x)) (c (s i)).target)
    (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (background η ψ : closedChartTwoForms c (holomorphicAtlasDerivative c))
    (hbackground : background ∈ realOneOneChartForms c (holomorphicAtlasDerivative c))
    (hη : η ∈ realOneOneChartForms c (holomorphicAtlasDerivative c))
    (hψ : IsAntiInvariantChartTwoForm ψ)
    (θ : smoothCompatibleChartForms c (holomorphicAtlasDerivative c) 1)
    (hExact : η = closedChartTwoForm_of_oneForm hTrans θ + ψ)
    (hPositive : ∀ i x, x ∈ (c (s i)).target → ψ.val (s i) x ≠ 0 →
      0 < coordinateWedgeTwo (background.val (s i) x) (coordinateTwoFormPower (ψ.val (s i) x) 2) b) :
    η ∈ exactChartTwoForms c (holomorphicAtlasDerivative c) := by
  classical
  let A := holomorphicAtlasDerivative c
  let C := c ∘ s
  let A' (i j : J) := A (s i) (s j)
  let R := closedChartTwoForms_restrict c A s
  let Ω := R background
  let E := R η
  let P := R ψ
  have hC (i j : J) (x : V) (hx : x ∈ ((C i).symm.trans (C j)).source) :
      ContDiffAt ℂ 2 ((C i).symm.trans (C j)) x := (hTrans (s i) (s j) x hx).contDiffAt
  have hD (i j : J) (x : V) (hx : x ∈ ((C i).symm.trans (C j)).source) :
      HasFDerivAt ((C i).symm.trans (C j)) (A' i j x) x :=
    (hTrans (s i) (s j) x hx).differentiableAt.hasFDerivAt
  have hDiff : η - ψ ∈ exactChartTwoForms c A := by
    have hEq : η - ψ = closedChartTwoForm_of_oneForm hTrans θ := by
      rw [hExact]
      abel
    rw [hEq]
    exact ⟨θ, fun _ _ _ => rfl⟩
  have hClass : (Submodule.Quotient.mk E : AtlasDeRhamTwo C A') = Submodule.Quotient.mk P := by
    have hEq : (Submodule.Quotient.mk η : AtlasDeRhamTwo c A) = Submodule.Quotient.mk ψ :=
      (atlasDeRhamTwo_classes_eq_iff c A η ψ).mpr hDiff
    exact congrArg (atlasDeRhamTwo_restrict c A s) hEq
  let pair := atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b C A' w hwOne hwSupp hwSmooth hC hD
  have hMixed : atlasMixedCurvatureIntegral (μ := μ) b C A' w Ω E P = 0 := by
    unfold atlasMixedCurvatureIntegral
    apply Finset.sum_eq_zero
    intro i _
    rw [show (0 : ℝ) = ∫ _ in (C i).target, (0 : ℝ) ∂μ from by simp]
    apply setIntegral_congr_fun (C i).open_target.measurableSet
    intro x hx
    let a := background.val (s i) x
    let e := η.val (s i) x
    let p := ψ.val (s i) x
    let U := coordinateTwoFormPower a 0
    change w i ((C i).symm x) * coordinateWedgeTwo a
      (coordinateWedgeTwo e (coordinateWedgeTwo p U)) b = 0
    rw [coordinateWedgeTwo_swap b a e, coordinateWedgeTwo_swap b a p]
    have hWedge := invariant_antiInvariant_twoForm_topWedge_eq_zero (k := 1) b e p a
      (hη (s i) x hx) (hψ (s i) x hx) (hbackground (s i) x hx)
    change coordinateWedgeTwo e (coordinateWedgeTwo p (coordinateWedgeTwo a U)) = 0 at hWedge
    rw [hWedge]
    simp
  have hSquare : atlasCurvatureSquareIntegral (μ := μ) b C A' w Ω P = 0 := by
    have hA := atlasDeRhamTwoMixedCurvaturePairing_mk (μ := μ) b C A' w hwOne hwSupp hwSmooth hC hD Ω P P
    have hB := atlasDeRhamTwoMixedCurvaturePairing_mk (μ := μ) b C A' w hwOne hwSupp hwSmooth hC hD Ω E P
    change pair (Submodule.Quotient.mk Ω) (Submodule.Quotient.mk P) (Submodule.Quotient.mk P) = _ at hA
    change pair (Submodule.Quotient.mk Ω) (Submodule.Quotient.mk E) (Submodule.Quotient.mk P) = _ at hB
    exact hA.symm.trans ((congrArg (fun a => pair (Submodule.Quotient.mk Ω) a
      (Submodule.Quotient.mk P)) hClass.symm).trans (hB.trans hMixed))
  have hNonneg (i : J) (x : V) (hx : x ∈ (C i).target) :
      0 ≤ coordinateWedgeTwo (Ω.val i x) (coordinateTwoFormPower (P.val i x) 2) b := by
    by_cases hz : ψ.val (s i) x = 0
    · change 0 ≤ coordinateWedgeTwo (background.val (s i) x) (coordinateTwoFormPower (ψ.val (s i) x) 2) b
      have hs : coordinateTwoFormPower (0 : V [⋀^Fin 2]→L[ℝ] ℝ) 2 = 0 :=
        map_zero (coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (0 : V [⋀^Fin 2]→L[ℝ] ℝ) 1))
      have hw : coordinateWedgeTwo (background.val (s i) x) (0 : V [⋀^Fin 4]→L[ℝ] ℝ) = 0 :=
        map_zero (coordinateWedgeTwoLinearRight (n := 4) (background.val (s i) x))
      rw [hz, hs, hw]
      exact le_rfl
    · exact (hPositive i x hx hz).le
  refine ⟨θ, ?_⟩
  intro i x hx
  have hZero : ψ.val i x = 0 := by
    by_contra! hz
    let q := (c i).symm x
    have hwSome : ∃ j, 0 < w j q := by
      by_contra! hn
      have hwZero (j : J) : w j q = 0 := le_antisymm (hn j) (hwNonneg j q)
      simpa only [hwZero, Finset.sum_const_zero, zero_ne_one] using hwOne q
    obtain ⟨j, hw⟩ := hwSome
    have hq : q ∈ (C j).source := hwSupp j (subset_closure hw.ne')
    let y := C j q
    have hy : y ∈ (C j).target := (C j).map_source hq
    have hW : 0 < w j ((C j).symm y) := by
      change 0 < w j ((C j).symm (C j q))
      rwa [(C j).left_inv hq]
    have hNZ : ψ.val (s j) y ≠ 0 := by
      intro hp
      apply hz
      have h := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible ψ)
        i (s j) x ⟨hx, hq⟩
      change ψ.val i x = (ψ.val (s j) y).compContinuousLinearMap _ at h
      rw [h, hp]
      rfl
    have hStrict := atlasCurvatureSquareIntegral_pos_of_density (μ := μ) b C A' w hwSupp hwSmooth hwNonneg
      Ω P hNonneg j y hy hW (hPositive j y hy hNZ)
    exact hStrict.ne' hSquare
  have h := congrArg (fun a : closedChartTwoForms c A => a.val i x) hExact
  change η.val i x = extDeriv (θ.val i) x + ψ.val i x at h
  rwa [hZero, add_zero] at h

end

end Uniruledness.AbelianCover
