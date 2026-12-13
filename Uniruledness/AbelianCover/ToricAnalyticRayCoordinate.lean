import Uniruledness.AbelianCover.ToricAnalyticFrameTransport

/-!
# Removing a ray coordinate by changing the local Cartier frame
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

theorem divisorLocalCharacter_boundary_chartFacet (i : MaximalChart) (t : Fin 3) :
    divisorLocalCharacter (boundaryDivisor (chartFacet i t)) i = dualCharacter i t := by
  apply character_eq_of_chartPairings_eq i
  intro a ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  rw [divisorLocalCharacter_pairing _ i (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩),
    dualCharacter_pairing, boundaryDivisor]
  simp only [(chartFacet_injective i).eq_iff]

set_option maxHeartbeats 6900000 in
/-- The ray coordinate in its canonical boundary frame is one on the common torus. -/
theorem toricAnalyticNormalizeFrame_rayCoordinate (i : MaximalChart) (t : Fin 3)
    (z : V) (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame (boundaryDivisor (chartFacet i t)) i (fun x => x t) z = 1 := by
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  have hx := toricVertexMonomialChange_ne_zero 0 i (fun j => hz j (Finset.mem_univ _))
  let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (dualCharacter i t))
  have hMonomial : toricLaurentMonomial x m = ∏ j : Fin 3, x j ^ (-chartCoordinates i (dualCharacter i t) j) := by
    rw [Fin.prod_univ_three]
    rfl
  change toricLaurentMonomial x (toricLaurentExponentEquiv.symm
    (-chartCoordinates i (divisorLocalCharacter (boundaryDivisor (chartFacet i t)) i))) * x t = 1
  rw [divisorLocalCharacter_boundary_chartFacet, hMonomial]
  have hP : (∏ j : Fin 3, x j ^ (-chartCoordinates i (dualCharacter i t) j)) = (x t)⁻¹ := by
    rw [Finset.prod_eq_single t]
    · simp [chartCoordinates, dualCharacter_pairing]
    · intro j _ hj
      simp [chartCoordinates, dualCharacter_pairing, Ne.symm hj]
    · simp
  rw [hP, inv_mul_cancel₀ (hx t)]

/-- A factor of the local ray coordinate cancels when its boundary divisor
is subtracted from the twist of the remaining factor. -/
theorem toricAnalyticNormalizeFrame_mul_rayCoordinate (d : InvariantDivisor) (i : MaximalChart)
    (t : Fin 3) (f : V → ℂ) (z : V) (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame d i ((fun x : V => x t) * f) z =
      toricAnalyticNormalizeFrame (d - boundaryDivisor (chartFacet i t)) i f z := by
  conv_lhs => rw [show d = boundaryDivisor (chartFacet i t) + (d - boundaryDivisor (chartFacet i t)) by abel]
  rw [toricAnalyticNormalizeFrame_mul _ _ _ _ _ _ hz, toricAnalyticNormalizeFrame_rayCoordinate _ _ _ hz, one_mul]

end

end Uniruledness.AbelianCover
