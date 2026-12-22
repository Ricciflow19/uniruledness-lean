import Uniruledness.AbelianCover.GlueSmoothChartCovectors
import Uniruledness.AbelianCover.HolomorphicCotangentExteriorDerivative
import Uniruledness.AbelianCover.LocalCurvaturePotentialCoboundary

/-!
# Gluing local potential differentials after holomorphic correction
-/

namespace Uniruledness.AbelianCover

open CategoryTheory TopologicalSpace
open scoped ContDiff

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

variable {M I J : Type} [TopologicalSpace M] {n : ℕ}
  {c : I → OpenPartialHomeomorph M (V n)} {U : J → Opens M}
  {η ζ : I → V n → V n [⋀^Fin 2]→L[ℝ] ℝ}
  [DecidableEq J] [Fintype J]

private abbrev Site := Opens.grothendieckTopology (TopCat.of M)
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M)

variable [HasSheafify (Site (M := M)) (ModuleCat ℂ)] [HasExt.{0} (Sheaves (M := M))]
variable [EnoughInjectives (Sheaves (M := M))]
variable (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  DifferentiableAt ℂ ((c i).symm.trans (c j)) x)

omit [DecidableEq J] [Fintype J] [HasSheafify (Site (M := M)) (ModuleCat ℂ)]
  [HasExt.{0} (Sheaves (M := M))] [EnoughInjectives (Sheaves (M := M))] in
private theorem potentialDifferenceCovector_eq_sub
    (p : LocalCurvaturePotentials c U η) (j l : J) (i : I) (x : V n)
    (hx : x ∈ cotangentChartDomain c (U j ⊓ U l) i) :
    potentialComplexCovector (fun y => p.potential l ((c i).symm y) - p.potential j ((c i).symm y)) x =
      potentialComplexCovector (p.potential l ∘ (c i).symm) x -
        potentialComplexCovector (p.potential j ∘ (c i).symm) x := by
  have hj : x ∈ cotangentChartDomain c (U j) i := ⟨hx.1, hx.2.1⟩
  have hl : x ∈ cotangentChartDomain c (U l) i := ⟨hx.1, hx.2.2⟩
  ext v
  simp only [potentialComplexCovector_apply, sub_apply]
  exact potentialComplexDifferential_sub (p.smooth l i x hl |>.differentiableAt (by norm_num))
    (p.smooth j i x hj |>.differentiableAt (by norm_num)) v

set_option maxHeartbeats 7900000 in
set_option backward.isDefEq.respectTransparency false in
/-- If a complex combination of two curvature classes vanishes,
its local potential covectors glue after subtracting holomorphic sections. -/
theorem exists_correctedCurvaturePotentialCovectors (hU : iSup U = ⊤)
    (p : LocalCurvaturePotentials c U η) (q : LocalCurvaturePotentials c U ζ)
    (hp : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ ∞ (p.potential j ∘ (c i).symm) x)
    (hq : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ ∞ (q.potential j ∘ (c i).symm) x)
    (r : ℂ) (hZero : localCurvaturePotentialDerivedClass hT hU p +
      r • localCurvaturePotentialDerivedClass hT hU q = 0) :
    ∃ (b : ∀ j, holomorphicCotangentSections c (U j)) (B : I → V n → V n →L[ℂ] ℂ),
      (∀ j i x, x ∈ cotangentChartDomain c (U j) i →
        B i x = potentialComplexCovector (p.potential j ∘ (c i).symm) x +
          r • potentialComplexCovector (q.potential j ∘ (c i).symm) x -
            holomorphicCotangentCoordinates c (U j) (b j) i x) ∧
      (∀ i, ContDiffOn ℝ ∞ (B i) (c i).target) ∧
      (∀ i k x, x ∈ ((c i).symm.trans (c k)).source →
        B i x = (B k (((c i).symm.trans (c k)) x)).comp (fderiv ℂ ((c i).symm.trans (c k)) x)) := by
  obtain ⟨b, hb⟩ := exists_holomorphicCurvatureCoboundary hT hU p q r hZero
  let P (j : J) (i : I) := potentialComplexCovector (p.potential j ∘ (c i).symm)
  let Q (j : J) (i : I) := potentialComplexCovector (q.potential j ∘ (c i).symm)
  let H (j : J) (i : I) := holomorphicCotangentCoordinates c (U j) (b j) i
  let F (j : J) (i : I) (x : V n) := P j i x + r • Q j i x - H j i x
  have hSmooth (j : J) (i : I) (x : V n) (hx : x ∈ cotangentChartDomain c (U j) i) :
      ContDiffAt ℝ ∞ (F j i) x := by
    have hH := (holomorphicCotangentCoordinates_contDiffOn c (U j) (b j) i).contDiffAt
      ((cotangentChartDomain_open c (U j) i).mem_nhds hx)
    exact ((potentialComplexCovector_contDiffAt (hp j i x hx)).add
      ((potentialComplexCovector_contDiffAt (hq j i x hx)).const_smul r)).sub hH
  have hAgree (j l : J) (i : I) (x : V n) (hx : x ∈ cotangentChartDomain c (U j ⊓ U l) i) :
      F j i x = F l i x := by
    have hj : x ∈ cotangentChartDomain c (U j) i := ⟨hx.1, hx.2.1⟩
    have hl : x ∈ cotangentChartDomain c (U l) i := ⟨hx.1, hx.2.2⟩
    have h := hb j l i x hx
    rw [potentialDifferenceCovector_eq_sub p j l i x hx, potentialDifferenceCovector_eq_sub q j l i x hx,
      ← holomorphicCotangentCoordinates_apply c (U l) (b l) i x hl,
      ← holomorphicCotangentCoordinates_apply c (U j) (b j) i x hj] at h
    symm
    apply sub_eq_zero.mp
    calc
      F l i x - F j i x =
          (P l i x - P j i x) + r • (Q l i x - Q j i x) - (H l i x - H j i x) := by
        simp only [F, smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr h
  have hChart (j : J) (i k : I) (x : V n) (hx : x ∈ cotangentChartDomain c (U j) i)
      (hk : (c i).symm x ∈ (c k).source) :
      F j i x = (F j k (c k ((c i).symm x))).comp (fderiv ℂ ((c i).symm.trans (c k)) x) := by
    have hP := potentialComplexCovector_chartChange c hT
      (fun i x hx => (p.smooth j i x hx).differentiableAt (by norm_num)) i k x hx hk
    have hQ := potentialComplexCovector_chartChange c hT
      (fun i x hx => (q.smooth j i x hx).differentiableAt (by norm_num)) i k x hx hk
    have hB := holomorphicCotangentCoordinates_chartChange c (U j) (b j) i k x hx hk
    change P j i x = _ at hP
    change Q j i x = _ at hQ
    change H j i x = _ at hB
    change P j i x + r • Q j i x - H j i x = _
    rw [hP, hQ, hB]
    ext v
    rfl
  obtain ⟨B, hLocal, hB, hCompat⟩ := exists_gluedSmoothComplexChartCovectors c U hU F hSmooth hAgree hChart
  exact ⟨b, B, hLocal, hB, hCompat⟩

end

end Uniruledness.AbelianCover
