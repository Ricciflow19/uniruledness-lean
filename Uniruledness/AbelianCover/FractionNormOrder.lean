import Uniruledness.AbelianCover.LocalNormOrder

/-!
# Order of the norm of a fraction above a discrete valuation ring
-/

namespace Uniruledness.AbelianCover

open Module UniqueFactorizationMonoid WithZero
open scoped BigOperators nonZeroDivisors

variable (R S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

variable [Algebra.IsSeparable (FractionRing R) (FractionRing S)]

include R in
/-- The residue-weighted sum of the prime multiplicities of a principal ideal. -/
noncomputable def relativePrincipalMultiplicity [DecidableEq (Ideal S)] (x : S) : ℕ :=
  let F := normalizedFactors (Ideal.span {x} : Ideal S)
  ∑ P ∈ F.toFinset, F.count P * P.inertiaDeg R

section GivenFractionFields

variable (F L : Type*) [Field F] [Field L] [Algebra F L]
variable [FiniteDimensional F L]
variable [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
variable [Algebra R L] [IsScalarTower R F L] [IsScalarTower R S L]

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fractionNorm_order_algebraMap [DecidableEq (Ideal S)] (x : S) (hx : x ≠ 0) :
    Ring.ordFrac R (Algebra.norm F (algebraMap S L x)) =
      Multiplicative.ofAdd (relativePrincipalMultiplicity R S x : ℤ) := by
  have hNorm : algebraMap R F (Algebra.intNorm R S x) = Algebra.norm F (algebraMap S L x) := by
    rw [Algebra.algebraMap_intNorm (L := L)]
  rw [← hNorm, Ring.ordFrac_eq_ord]
  have hn : Algebra.intNorm R S x ≠ 0 := fun h => hx (Algebra.intNorm_eq_zero.mp h)
  exact Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    (integralNorm_order_eq_weightedPrimeCounts R S x hx)

set_option backward.isDefEq.respectTransparency false in
/-- The weighted norm formula in any specified fraction fields of the two rings. -/
theorem fractionNorm_order_eq_weightedPrimeCounts_over [DecidableEq (Ideal S)]
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ring.ordFrac R (Algebra.norm F (algebraMap S L a / algebraMap S L b)) =
      Multiplicative.ofAdd ((relativePrincipalMultiplicity R S a : ℤ) - relativePrincipalMultiplicity R S b) := by
  let x := algebraMap S L a
  let y := algebraMap S L b
  let N : L →* F := Algebra.norm F
  have h : N (x / y) = N x / N y := by simp [N, div_eq_mul_inv, Algebra.norm_inv]
  change Ring.ordFrac R (N (x / y)) = _
  rw [h, map_div₀, fractionNorm_order_algebraMap R S F L a ha, fractionNorm_order_algebraMap R S F L b hb,
    ← WithZero.coe_div] <;> rfl

end GivenFractionFields

/-- The order of a field norm is the residue-weighted multiplicity of
the numerator minus that of the denominator. -/
theorem fractionNorm_order_eq_weightedPrimeCounts_of_div [DecidableEq (Ideal S)]
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ring.ordFrac R (Algebra.norm (FractionRing R)
      (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b)) =
      Multiplicative.ofAdd ((relativePrincipalMultiplicity R S a : ℤ) - relativePrincipalMultiplicity R S b) :=
  fractionNorm_order_eq_weightedPrimeCounts_over R S (FractionRing R) (FractionRing S) a b ha hb

end Uniruledness.AbelianCover
