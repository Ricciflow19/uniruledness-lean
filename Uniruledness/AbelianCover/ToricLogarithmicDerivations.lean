import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.Abel
import Uniruledness.AppendixA.ToricVertexMonomials

/-!
# Logarithmic derivations on the toric chart rings

Pairing characters with a ray gives a derivation on every face ring. These
derivations restrict along face inclusions and read the coefficients of
Kähler differentials in the logarithmic frame.
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential

variable (R : Type*) [CommRing R]

private noncomputable def characterWeightLinear {M : Type*} [AddCommMonoid M]
    (weight : M →+ ℤ) : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M :=
  (Finsupp.lsum R (fun m => (weight m : R) • AddMonoidAlgebra.lsingle m)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
private theorem characterWeightLinear_single {M : Type*} [AddCommMonoid M]
    (weight : M →+ ℤ) (m : M) (r : R) :
    characterWeightLinear R weight (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m ((weight m : R) * r) := by
  simp [characterWeightLinear, smul_eq_mul]

private noncomputable def characterWeightDerivation {M : Type*} [AddCommMonoid M]
    (weight : M →+ ℤ) : Derivation R (AddMonoidAlgebra R M) (AddMonoidAlgebra R M) :=
  Derivation.mk' (characterWeightLinear R weight) (by
    intro x y
    induction x using AddMonoidAlgebra.induction_linear generalizing y with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [add_mul, map_add, add_smul, smul_add, h₁, h₂]
      abel
    | single a r =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
        simp only [mul_add, map_add, add_smul, smul_add, h₁, h₂]
        abel
      | single b t =>
        simp only [smul_eq_mul, AddMonoidAlgebra.single_mul_single, characterWeightLinear_single,
          map_add, Int.cast_add, ← AddMonoidAlgebra.single_add]
        congr 1
        ring)

/-- The derivation paired with an invariant ray on an affine face.
Its value on a monomial is the ray pairing times that monomial. -/
noncomputable def toricRayDerivation (s : Finset (Fin 6)) (ρ : Fin 6) :
    Derivation R (ChartRing R s) (ChartRing R s) :=
  characterWeightDerivation R ((rayPairing ρ).comp (characterMonoid s).subtype)

@[simp]
theorem toricRayDerivation_single (s : Finset (Fin 6)) (ρ : Fin 6)
    (m : characterMonoid s) (r : R) :
    toricRayDerivation R s ρ (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m ((rayPairing ρ m : R) * r) :=
  characterWeightLinear_single R _ m r

/-- The same ray pairing computes the derivation before and after restricting
to any face. -/
theorem toricRayDerivation_restrict {s t : Finset (Fin 6)} (h : t ⊆ s) (ρ : Fin 6)
    (x : ChartRing R s) :
    toricRayDerivation R t ρ (restrictChartRing R h x) =
      restrictChartRing R h (toricRayDerivation R s ρ x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r => simp only [restrictChartRing_single, toricRayDerivation_single]; rfl

/-- The ray component of a Kähler differential in logarithmic coordinates. -/
noncomputable def toricRayCotangent (s : Finset (Fin 6)) (ρ : Fin 6) :
    Ω[ChartRing R s⁄R] →ₗ[ChartRing R s] ChartRing R s :=
  (toricRayDerivation R s ρ).liftKaehlerDifferential

@[simp]
theorem toricRayCotangent_D (s : Finset (Fin 6)) (ρ : Fin 6) (x : ChartRing R s) :
    toricRayCotangent R s ρ (D R (ChartRing R s) x) = toricRayDerivation R s ρ x :=
  Derivation.liftKaehlerDifferential_comp_D _ _

/-- On a maximal chart, differentiation of the (r)-th coordinate has
logarithmic component equal to that coordinate at its own ray. -/
theorem toricRayCotangent_chartCoordinate (i : MaximalChart) (r j : Fin 3) :
    toricRayCotangent R (chartFacets i) (chartFacet i j)
        (D R (ChartRing R (chartFacets i)) (chartCoordinateMonomial R i r)) =
      if r = j then chartCoordinateMonomial R i r else 0 := by
  rw [toricRayCotangent_D]
  by_cases h : r = j <;> simp [chartCoordinateMonomial, dualCharacter_pairing, h]

end Uniruledness.AbelianCover
