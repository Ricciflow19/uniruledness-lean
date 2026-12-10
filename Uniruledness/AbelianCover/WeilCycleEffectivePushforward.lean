import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Pushforward of effective Weil cycles
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Function
open scoped BigOperators

universe u

noncomputable section

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p] [CompactSpace X]

private abbrev WeilCycles (Z : Scheme.{u}) := AlgebraicCycle.weilDivisors Z ℤ
private abbrev w (x : X) := (AlgebraicCycle.mapCoeff p Order.coheight Order.coheight x : ℤ)
private abbrev push (D : AlgebraicCycle X ℤ) := AlgebraicCycle.map p Order.coheight Order.coheight D

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem push_isWeilDivisor (D : WeilCycles X) :
    AlgebraicCycle.IsWeilDivisor (push p D.val) := by
  apply Function.locallyFinsupp.support_map_subset_of_forall_mem
    (s := {x : X | Order.coheight x = 1})
  · exact AlgebraicCycle.mem_weilDivisors.mp D.property
  · intro x hx hw
    change Order.coheight x = 1 at hx
    change Order.coheight (p x) = 1
    by_contra hn
    apply hw
    change w p x = 0
    simp [w, AlgebraicCycle.mapCoeff, hx, Ne.symm hn]

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem push_add (D E : AlgebraicCycle X ℤ) :
    push p (D + E) = push p D + push p E := by
  classical
  ext y
  let S : Set X := p ⁻¹' {y}
  let a : X → ℤ := S.indicator (fun x => D x * w p x)
  let b : X → ℤ := S.indicator (fun x => E x * w p x)
  have ha : (Function.support a).Finite := D.finite_support.subset (by
    intro x hx
    apply Function.mem_support.mpr
    intro hz
    apply hx
    simp [a, hz])
  have hb : (Function.support b).Finite := E.finite_support.subset (by
    intro x hx
    apply Function.mem_support.mpr
    intro hz
    apply hx
    simp [b, hz])
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, push,
    AlgebraicCycle.map, Function.locallyFinsupp.map_apply, finsum_mem_def]
  change (∑ᶠ x, S.indicator (fun x => (D x + E x) * w p x) x) =
    (∑ᶠ x, a x) + ∑ᶠ x, b x
  have hab : S.indicator (fun x => (D x + E x) * w p x) = a + b := by
    funext x
    by_cases hx : x ∈ S <;> simp [a, b, hx, add_mul]
  rw [hab]
  exact finsum_add_distrib ha hb

/-- Codimension-one cycle pushforward along a quasicompact morphism,
with the weights prescribed by the residue field degrees. -/
def weilCyclePushforward : WeilCycles X →+ WeilCycles Y where
  toFun D := ⟨push p D.val, AlgebraicCycle.mem_weilDivisors.mpr (push_isWeilDivisor p D)⟩
  map_zero' := by
    apply Subtype.ext
    ext y
    change (∑ᶠ x ∈ p ⁻¹' {y}, (0 : ℤ) * w p x) = 0
    simp
  map_add' D E := Subtype.ext (push_add p D.val E.val)

/-- Pushforward of an effective Weil cycle remains effective. -/
theorem weilCyclePushforward_nonneg (D : WeilCycles X) (hD : ∀ x, 0 ≤ D.val x) (y : Y) :
    0 ≤ (weilCyclePushforward p D).val y := by
  change 0 ≤ ∑ᶠ x ∈ p ⁻¹' {y}, D.val x * w p x
  rw [finsum_mem_def]
  apply finsum_nonneg
  intro x
  by_cases hx : x ∈ p ⁻¹' {y}
  · simpa only [Set.indicator_of_mem hx] using mul_nonneg (hD x) (Int.natCast_nonneg _)
  · simp [Set.indicator_of_notMem hx]

end

end Uniruledness.AbelianCover
