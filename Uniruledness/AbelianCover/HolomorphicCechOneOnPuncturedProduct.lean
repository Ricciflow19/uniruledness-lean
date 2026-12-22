import Uniruledness.AbelianCover.DolbeaultPuncturedProduct
import Uniruledness.AbelianCover.HolomorphicCechOneOnAffineSpace

/-!
# Holomorphic Čech primitives on products of filled and punctured planes
-/

namespace Uniruledness.AbelianCover

open Set

private abbrev V := Fin 3 → ℂ

/-- The holomorphic function cocycles on any open cover of a toric
coordinate domain have holomorphic primitives on the same cover. -/
theorem exists_holomorphicCechOnePrimitive_puncturedProduct {ι : Type*}
    (J : Finset (Fin 3)) (U : ι → Set V)
    (hOpen : ∀ i, IsOpen (U i)) (hUS : ∀ i, U i ⊆ puncturedCoordinates J)
    (hCover : ∀ x ∈ puncturedCoordinates J, ∃ i, x ∈ U i)
    (b : ι → ι → V → ℂ) (hb : ∀ i j, DifferentiableOn ℂ (b i j) (U i ∩ U j))
    (hCocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      b i k x = b i j x + b j k x) :
    ∃ h : ι → V → ℂ, (∀ i, DifferentiableOn ℂ (h i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → b i j x = h j x - h i x :=
  exists_holomorphicCechOnePrimitive_of_dolbeault (isOpen_puncturedCoordinates J)
    (exists_dolbeaultPotential_puncturedProduct J) U hOpen hUS hCover b hb hCocycle

end Uniruledness.AbelianCover
