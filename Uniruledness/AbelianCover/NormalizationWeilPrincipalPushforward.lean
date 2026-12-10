import Uniruledness.AbelianCover.NormalizationFiberNorm
import Uniruledness.AbelianCover.NormalizationSectionRestriction
import Uniruledness.AbelianCover.WeilCycleEffectivePushforward

/-!
# Principal Weil divisors push forward by the function-field norm
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] (L : Type u) [Field L]
variable [CharZero X.functionField] [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable [IsNoetherian (fieldNormalization X L)] [CompactSpace (fieldNormalization X L)]

private abbrev f := fieldNormalizationMap X L

set_option maxRecDepth 6144 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pushforward of a principal divisor on the normalization is
the principal divisor of the norm in the actual function fields. -/
theorem normalizationWeilCyclePushforward_principal
    (U₀ : X.Opens) [Nonempty U₀] (hU₀ : IsAffineOpen U₀)
    (hDVR : ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x))
    (z : (fieldNormalization X L).functionFieldˣ) :
    let e := fieldNormalizationFunctionFieldEquiv X L U₀ hU₀
    let N : (fieldNormalization X L).functionField →* X.functionField :=
      (Algebra.norm X.functionField : L →* X.functionField).comp e.toMonoidHom
    principalWeilDivisor (X := X) (Additive.ofMul (Units.map N z)) =
      weilCyclePushforward (f X L) (principalWeilDivisor (Additive.ofMul z)) := by
  let Z := fieldNormalization X L
  let p := f X L
  let e := fieldNormalizationFunctionFieldEquiv X L U₀ hU₀
  let w : Z.functionField := z
  let v := Algebra.norm X.functionField (e w)
  apply Subtype.ext
  ext x
  change Scheme.ord v x = ∑ᶠ y ∈ p ⁻¹' {x},
    Scheme.ord w y * AlgebraicCycle.mapCoeff p coheight coheight y
  by_cases hx : coheight x = 1
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hRange : x ∈ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      exact hxU
    obtain ⟨q, rfl⟩ := hRange
    let x := hU.fromSpec q
    letI : Nonempty U := ⟨⟨x, affineOpen_fromSpec_mem hU q⟩⟩
    have he := fieldNormalizationFunctionFieldEquiv_eq X L U₀ U hU₀ hU
    have hv : v = Algebra.norm X.functionField (fieldNormalizationFunctionFieldEquiv X L U hU w) :=
      congrArg (fun e' : Z.functionField ≃+* L => Algebra.norm X.functionField (e' w)) he
    rw [hv, normalizationFiber_normOrder_eq_finsum X L hU q (hDVR x hx) w z.ne_zero]
    let a (y : Z) : ℤ := Scheme.ord w y * p.residueDegree y
    have ha : (∑ᶠ y : p.fiber x, a (p.fiberι x y)) = ∑ᶠ y ∈ p ⁻¹' {x}, a y := by
      rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv (p.fiberHomeo x).toEquiv]
      rfl
    change (∑ᶠ y : p.fiber x, a (p.fiberι x y)) = _
    rw [ha]
    apply finsum_mem_congr rfl
    intro y hy
    have hyx : p y = x := Set.mem_singleton_iff.mp hy
    change Scheme.ord w y * (p.residueDegree y : ℤ) = _
    by_cases h : coheight y = 1
    · have hHeight : coheight y = coheight (p y) := h.trans (hyx.symm ▸ hx.symm)
      rw [AlgebraicCycle.mapCoeff, if_pos hHeight]
    · simp [Scheme.ord_eq_zero_of_coheight_neq_one h]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hx]
    calc
      (0 : ℤ) = ∑ᶠ y ∈ p ⁻¹' {x}, (0 : ℤ) := by simp
      _ = _ := by
        apply finsum_mem_congr rfl
        intro y hy
        have hyx : p y = x := Set.mem_singleton_iff.mp hy
        by_cases h : coheight y = 1
        · have hHeight : coheight y ≠ coheight (p y) := by
            rw [h, hyx]
            exact Ne.symm hx
          rw [AlgebraicCycle.mapCoeff, if_neg hHeight, Nat.cast_zero, mul_zero]
        · simp [Scheme.ord_eq_zero_of_coheight_neq_one h]

/-- The norm identity gives a pushforward on actual Weil divisor classes. -/
def normalizationWeilClassPushforward
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (hDVR : ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x)) :
    WeilDivisorClassGroup (X := fieldNormalization X L) →+ WeilDivisorClassGroup (X := X) :=
  weilClassPushforward (f X L) (fun z =>
    ⟨_, normalizationWeilCyclePushforward_principal X L U hU hDVR z.toMul⟩)

end

end Uniruledness.AbelianCover
