import Uniruledness.AbelianCover.InvolutionQuotientTopology
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Complex squaring provides the ordinary smooth topological model of a codimension-two sign quotient
-/

namespace Uniruledness.AbelianCover

open Set Topology Filter Function
open scoped ContDiff Topology

noncomputable section

private def negComplex (z : ℂ) : ℂ := -z

private theorem negComplex_involutive : Involutive negComplex := fun z => neg_neg z

/-- The actual complex square map has precisely the sign orbits as its fibers. -/
theorem complexSquare_eq_iff_signOrbit (z w : ℂ) :
    z ^ 2 = w ^ 2 ↔ w = z ∨ w = -z := by
  constructor
  · intro h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h.symm
  · rintro (rfl | rfl) <;> ring

/-- Complex squaring is an open quotient map, also at the origin. -/
theorem complexSquare_isOpenQuotientMap : IsOpenQuotientMap (fun z : ℂ => z ^ 2) :=
  Complex.isOpenQuotientMap_pow 2

private abbrev Q := InvolutionOrbitSpace negComplex negComplex_involutive
private abbrev q := involutionOrbitMap negComplex negComplex_involutive

private def complexSquareOrbitMap : Q → ℂ :=
  Quotient.lift (fun z => z ^ 2) (by
    intro z w h
    change w = z ∨ w = -z at h
    exact (complexSquare_eq_iff_signOrbit z w).mpr h)

private theorem complexSquareOrbitMap_apply (z : ℂ) : complexSquareOrbitMap (q z) = z ^ 2 := rfl

private theorem complexSquareOrbitMap_continuous : Continuous complexSquareOrbitMap :=
  (involutionOrbitMap_isQuotientMap negComplex negComplex_involutive).continuous_iff.mpr
    (continuous_id.pow 2)

private theorem complexSquareOrbitMap_injective : Injective complexSquareOrbitMap := by
  intro p r h
  obtain ⟨z, rfl⟩ := involutionOrbitMap_surjective negComplex negComplex_involutive p
  obtain ⟨w, rfl⟩ := involutionOrbitMap_surjective negComplex negComplex_involutive r
  exact (involutionOrbitMap_eq_iff negComplex negComplex_involutive z w).mpr
    ((complexSquare_eq_iff_signOrbit z w).mp h)

private theorem complexSquareOrbitMap_surjective : Surjective complexSquareOrbitMap := by
  intro w
  obtain ⟨z, hz⟩ := complexSquare_isOpenQuotientMap.surjective w
  exact ⟨q z, hz⟩

private theorem complexSquareOrbitMap_open : IsOpenMap complexSquareOrbitMap := by
  intro S hS
  have hEq : complexSquareOrbitMap '' S = (fun z : ℂ => z ^ 2) '' (q ⁻¹' S) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, rfl⟩ := involutionOrbitMap_surjective negComplex negComplex_involutive p
      exact ⟨z, hp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨q z, hz, rfl⟩
  rw [hEq]
  exact complexSquare_isOpenQuotientMap.isOpenMap _ (hS.preimage (involutionOrbitMap_continuous negComplex negComplex_involutive))

/-- The complex sign orbit space is homeomorphic to the ordinary plane,
with square coordinates on all orbits, including the fixed point. -/
def complexSquareInvolutionHomeomorph : Q ≃ₜ ℂ :=
  (Equiv.ofBijective complexSquareOrbitMap ⟨complexSquareOrbitMap_injective, complexSquareOrbitMap_surjective⟩).toHomeomorphOfContinuousOpen
    complexSquareOrbitMap_continuous complexSquareOrbitMap_open

@[simp] theorem complexSquareInvolutionHomeomorph_apply (z : ℂ) :
    complexSquareInvolutionHomeomorph (q z) = z ^ 2 := rfl

/-- Conjugating a complex normal coordinate commutes with the quotient square coordinate. -/
theorem complexSquare_conj_equivariant (z : ℂ) :
    (star z) ^ 2 = star (z ^ 2) := by
  simp

/-- The regular part of the quotient squaring coordinate is an ordinary
smooth real function (the derivative is multiplication by twice the complex input). -/
theorem complexSquare_contDiff : ContDiff ℝ ∞ (fun z : ℂ => z ^ 2) :=
  contDiff_id.pow 2

end

end Uniruledness.AbelianCover
