import Uniruledness.AbelianCover.MarkedIndexOneEliminationAtPSCCut
import Uniruledness.AbelianCover.FramedFamilyTransportWithCutoffs

/-! Exact framed families can be expressed in any regular-level
atlases on their marked source and target. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev K := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin 7 → ℝ) M] [IsManifold K ∞ M]

set_option maxHeartbeats 6000000 in
/-- The identity on the common subset in the two marked Euclidean
level models. -/
def RegularLevelAtlas.euclideanDiffeomorphOfEqualLevel
    {f g : M → ℝ} {a b : ℝ}
    (A : RegularLevelAtlas (I := Fin 7) f a 6) (B : RegularLevelAtlas (I := Fin 7) g b 6)
    (h : ∀ x, f x = a ↔ g x = b) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    letI := realLinearChartedSpace (M := {x // f x = a}) levCoordinates
    letI := realLinearChartedSpace (M := {x // g x = b}) levCoordinates
    {x // f x = a} ≃ₘ^∞⟮H, H⟯ {x // g x = b} := by
  let X := {x // f x = a}
  let Y := {x // g x = b}
  let := A.chartedSpace
  let := B.chartedSpace
  let := A.isManifold
  let := B.isManifold
  let D := A.diffeomorphOfEqualLevel B h
  let E := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) levCoordinates
  let F := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) levCoordinates
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  exact (E.symm.trans D).trans F

set_option maxHeartbeats 6000000 in
/-- Change both regular-level atlases on the marked subsets,
transporting the entire framed family with its cutoff functions. -/
theorem HasExactFramedCircleFamilyBetweenMarks.change_marks
    {ι : Type} [Finite ι]
    {f g f' g' : M → ℝ} {a b a' b' : ℝ}
    {A : RegularLevelAtlas (I := Fin 7) f a 6} {B : RegularLevelAtlas (I := Fin 7) g b 6}
    (A' : RegularLevelAtlas (I := Fin 7) f' a' 6) (B' : RegularLevelAtlas (I := Fin 7) g' b' 6)
    (hA : ∀ x, f' x = a' ↔ f x = a) (hB : ∀ x, g x = b ↔ g' x = b')
    (h : HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g a b A B) :
    HasExactFramedCircleFamilyBetweenMarks (ι := ι) f' g' a' b' A' B' := by
  let X := {x // f x = a}
  let X' := {x // f' x = a'}
  let Y := {x // g x = b}
  let Y' := {x // g' x = b'}
  let := A.chartedSpace
  let := B.chartedSpace
  let := A'.chartedSpace
  let := B'.chartedSpace
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := X') levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace (M := Y') levCoordinates
  obtain ⟨T, r, s, hr, hrs, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, ⟨S⟩⟩ := h
  let D := A'.euclideanDiffeomorphOfEqualLevel A hA
  let E := B.euclideanDiffeomorphOfEqualLevel B' hB
  obtain ⟨T', hRad', hDisj', σ, hσ, hR', hBelow', hOff', hS'⟩ :=
    exists_transported_framed_circle_family_with_cutoffs T hRad hDisj ρ hρ hR hBelow hOff S D E
  exact ⟨T', r, s, hr, hrs, hRad', hDisj', σ, hσ, hR', hBelow', hOff', hS'⟩

omit [IsManifold K ∞ M] in
theorem HasFramedCircleFamilySurgeryBetweenMarkedLevels.to_exact
    {ι : Type} [Finite ι] [Nonempty ι] {f : M → ℝ} {a b : ℝ}
    {A : RegularLevelAtlas (I := Fin 7) f a 6} {B : RegularLevelAtlas (I := Fin 7) f b 6}
    (h : HasFramedCircleFamilySurgeryBetweenMarkedLevels (ι := ι) f a b A B) :
    HasExactFramedCircleFamilyBetweenMarks (ι := ι) f f a b A B := by
  obtain ⟨T, r, s, hr, hrs, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, hS, _⟩ := h
  exact ⟨T, r, s, hr, hrs, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, hS⟩

end

end Uniruledness.AbelianCover
