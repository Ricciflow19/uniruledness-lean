import Uniruledness.AbelianCover.AffineFieldPoints
import Uniruledness.AppendixA.ClosedAffineComplexPoints

/-!
# Zariski opens in ordinary complex affine coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA

noncomputable section

variable {I : Type}

/-- The scheme point of the affine spectrum corresponding to an
ordinary complex coordinate vector. -/
def complexAffineEvaluationPrime (z : I → ℂ) : PrimeSpectrum (MvPolynomial I ℂ) :=
  affineFieldPoint (MvPolynomial.aeval (R := ℂ) z).toRingHom

/-- The evaluation morphism maps the unique complex scheme point to
the prime ideal of functions vanishing at the given coordinates. -/
theorem complexAffinePoint_closedPoint (z : I → ℂ) :
    complexAffinePoint z (IsLocalRing.closedPoint ℂ) = complexAffineEvaluationPrime z := by
  have h : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [h]
  rfl

/-- The evaluation map is continuous from ordinary complex
coordinates to the Zariski topology on the affine spectrum. -/
theorem complexAffineEvaluationPrime_continuous : Continuous (complexAffineEvaluationPrime (I := I)) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨g, rfl⟩
  have h : complexAffineEvaluationPrime ⁻¹' (PrimeSpectrum.basicOpen g : Set _) =
      (fun z : I → ℂ => MvPolynomial.aeval z g) ⁻¹' {0}ᶜ := by
    ext z
    exact affineFieldPoint_mem_basicOpen (MvPolynomial.aeval z).toRingHom g
  rw [h]
  exact isOpen_compl_singleton.preimage (complexPolynomialEvaluation_continuous g)

end

end Uniruledness.AbelianCover
