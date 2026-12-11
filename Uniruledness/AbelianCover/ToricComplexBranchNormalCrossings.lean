import Uniruledness.AbelianCover.ExplicitBranchAnalyticCoordinates
import Uniruledness.AbelianCover.ExplicitBranchComplexSlice
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# The ordinary complex branch divisors and their transverse intersections
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

theorem toricComplexBranchDivisor_exists_simple_point (b : Fin 4) :
    ∃ q : toricComplexPoints, ∀ j : Fin 4, q ∈ toricComplexBranchDivisor j ↔ j = b := by
  obtain ⟨z, hz⟩ := hBranchPolynomialSections_exists_exact_single_complexZero b
  obtain ⟨a, _, ha, _⟩ := toricComplexPoints_has_vertex_chart (0 : MaximalChart)
  exact ⟨a z, fun j => (toricComplexBranchDivisor_chart 0 a ha j z).trans (hz j)⟩

theorem toricComplexBranchDivisors_exists_pairwise_point (b c : Fin 4) (h : b ≠ c) :
    ∃ q : toricComplexPoints, ∀ j : Fin 4, q ∈ toricComplexBranchDivisor j ↔ j = b ∨ j = c := by
  obtain ⟨z, hz⟩ := hBranchPolynomialSections_exists_exact_pair_complexZero b c h
  obtain ⟨a, _, ha, _⟩ := toricComplexPoints_has_vertex_chart (0 : MaximalChart)
  exact ⟨a z, fun j => (toricComplexBranchDivisor_chart 0 a ha j z).trans (hz j)⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a complex point, the branch divisors through that point are
distinct coordinate hyperplanes in a local holomorphic coordinate system. -/
theorem toricComplexBranchDivisors_have_normalCrossings_coordinates (q : toricComplexPoints) :
    ∃ (a : V → toricComplexPoints) (z : V) (e : OpenPartialHomeomorph V V)
      (π : Equiv.Perm (Fin 4)) (B : Finset (Fin 3)),
      IsOpenEmbedding a ∧ a z = q ∧ z ∈ e.source ∧ AnalyticAt ℂ e z ∧ AnalyticAt ℂ e.symm (e z) ∧
      (∀ j, j ∈ B ↔ q ∈ toricComplexBranchDivisor (π j.castSucc)) ∧
      ∀ᶠ w in 𝓝 z, a w ∉ toricComplexBranchDivisor (π 3) ∧
        ∀ j : Fin 3, a w ∈ toricComplexBranchDivisor (π j.castSucc) ↔ j ∈ B ∧ e w j = 0 := by
  obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart q
  obtain ⟨a, hOpen, ha, hRange⟩ := toricComplexPoints_has_vertex_chart i
  obtain ⟨z, rfl⟩ : q ∈ range a := (congrArg (fun T => q ∈ T) hRange).mpr hi
  obtain ⟨π, _, _, _, hD, _, _, _, _⟩ := hBranchPolynomialSections_has_analyticCoordinates i z
  obtain ⟨B, r, e, hB, hR, hZ, hE, hAna, hInv⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_with_inverse_for_permutation i z π
  let f (b : Fin 4) (w : V) := MvPolynomial.aeval w (hBranchPolynomialSection ℂ i b)
  have hNonzero (b : Fin 4) (hb : f b z ≠ 0) : ∀ᶠ w in 𝓝 z, a w ∉ toricComplexBranchDivisor b := by
    have hCont : Continuous (f b) := complexPolynomialEvaluation_continuous _
    have hOpen : IsOpen {w | f b w ≠ 0} := isOpen_ne_fun hCont continuous_const
    exact (hOpen.eventually_mem hb).mono fun w hw h => hw ((toricComplexBranchDivisor_chart i a ha b w).mp h)
  have hOff : ∀ᶠ w in 𝓝 z, ∀ j : Fin 3, j ∉ B → a w ∉ toricComplexBranchDivisor (π j.castSucc) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ B
    · exact Eventually.of_forall (fun _ h => (h hj).elim)
    · exact (hNonzero _ (fun hz => hj ((hB j).mpr hz))).mono fun _ h _ => h
  refine ⟨a, z, e, π, B, hOpen, rfl, hZ, hAna, hInv,
    fun j => (hB j).trans (toricComplexBranchDivisor_chart i a ha _ z).symm, ?_⟩
  filter_upwards [hNonzero (π 3) hD, hOff] with w hw hAway
  refine ⟨hw, fun j => ?_⟩
  by_cases hj : j ∈ B
  · rw [toricComplexBranchDivisor_chart i a ha, congrFun (congrFun hE w) j, hR j hj]
    simp only [hj, true_and]
  · simp only [hAway j hj, hj, false_and]

end

end Uniruledness.AbelianCover
