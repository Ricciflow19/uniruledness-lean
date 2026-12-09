import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.NumDen
import Uniruledness.AppendixA.AffineChartVanishingOrders

/-!
# Rational functions without poles in a factorial affine chart
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Order

universe u

variable {X : Scheme.{u}} [IsIntegral X] {A : CommRingCat.{u}}
  (f : Spec A ⟶ X) [IsOpenImmersion f] [Nonempty (Spec A)]

set_option backward.isDefEq.respectTransparency false in
/-- The function field is the fraction ring of the coordinates of a nonempty affine chart. -/
theorem affineChartFunctionFieldMap_isFractionRing :
    letI := (affineChartFunctionFieldMap f).hom.toAlgebra
    IsFractionRing A X.functionField := by
  letI := (affineChartFunctionFieldMap f).hom.toAlgebra
  let U := f ''ᵁ (⊤ : (Spec A).Opens)
  letI : Nonempty U := by
    obtain ⟨p⟩ : Nonempty (Spec A) := inferInstance
    exact ⟨⟨f p, ⟨p, trivial, rfl⟩⟩⟩
  have hU : IsAffineOpen U := by
    rw [show U = f.opensRange from f.image_top_eq_opensRange]
    exact isAffineOpen_opensRange f
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  exact IsFractionRing.of_ringEquiv_left
    (affineChartCoordinates f).commRingCatIsoToRingEquiv (fun _ => rfl)

variable [IsLocallyNoetherian X]

/-- An affine coordinate has nonnegative order at every point of its chart. -/
theorem affineChartFunctionFieldMap_order_nonneg (p : Spec A) (a : A) (ha : a ≠ 0) :
    0 ≤ Scheme.ord (affineChartFunctionFieldMap f a) (f p) := by
  have hp : f p ∈ f ''ᵁ (⊤ : (Spec A).Opens) := ⟨p, trivial, rfl⟩
  have h := affineChartStalkMap_functionField f hp a
  have hne : affineChartStalkMap f hp a ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at h
    exact ha ((affineChartFunctionFieldMap_injective f) (h.symm.trans (map_zero _).symm))
  rw [← h]
  exact Scheme.ord_algebraMap_nonneg hne

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero rational function with no pole on a factorial affine chart is a chart coordinate. -/
theorem exists_affineCoordinate_of_nonneg_orders [IsDomain A] [UniqueFactorizationMonoid A]
    (w : X.functionField) (hw : w ≠ 0)
    (h : ∀ p : Spec A, coheight p = 1 → 0 ≤ Scheme.ord w (f p)) :
    ∃ a : A, affineChartFunctionFieldMap f a = w := by
  letI := (affineChartFunctionFieldMap f).hom.toAlgebra
  letI := affineChartFunctionFieldMap_isFractionRing f
  letI : IsNoetherianRing A :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion f)
  let n := IsFractionRing.num A w
  let d : A := IsFractionRing.den A w
  have hn : n ≠ 0 := fun h => hw (IsFractionRing.eq_zero_of_num_eq_zero h)
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den A w).prop
  have hden : IsUnit d := by
    by_contra hdu
    obtain ⟨r, hir, hrdiv⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd
    have hr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hir
    let p : Spec A := ⟨Ideal.span {r}, (Ideal.span_singleton_prime hr.ne_zero).mpr hr⟩
    have hp : coheight p = 1 := (idealHeight_eq_coheight A p).symm.trans
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hr.ne_zero) hr.not_isUnit)
    have hnum : n ∉ p.asIdeal := by
      intro hm
      have hnDiv : r ∣ n := Ideal.mem_span_singleton.mp hm
      exact hr.not_isUnit (IsFractionRing.num_den_reduced A w hnDiv hrdiv)
    have hnumOrd := affineChartFunctionFieldMap_order_eq_zero f p n hnum
    obtain ⟨b, hb⟩ := hrdiv
    have hbne : b ≠ 0 := fun hzero => hd (hb.trans (by simp [hzero]))
    have hfield (a : A) (ha : a ≠ 0) : affineChartFunctionFieldMap f a ≠ 0 :=
      fun hz => ha ((affineChartFunctionFieldMap_injective f) (hz.trans (map_zero _).symm))
    have hdenOrd : 0 < Scheme.ord (affineChartFunctionFieldMap f d) (f p) := by
      rw [hb, map_mul, Scheme.ord_mul (hfield r hr.ne_zero) (hfield b hbne),
        affineChartFunctionFieldMap_order_eq_one f p r hr.ne_zero rfl]
      have := affineChartFunctionFieldMap_order_nonneg f p b hbne
      omega
    have hw' : affineChartFunctionFieldMap f n / affineChartFunctionFieldMap f d = w :=
      IsFractionRing.mk'_num_den' A w
    have hpOrd := h p hp
    rw [← hw', Scheme.ord_div _ (hfield n hn) (hfield d hd), hnumOrd] at hpOrd
    omega
  exact IsFractionRing.isInteger_of_isUnit_den hden

/-- A rational function with zero order along an affine factorial chart is a chart unit. -/
theorem exists_affineUnit_of_zero_orders [IsDomain A] [UniqueFactorizationMonoid A]
    (w : X.functionFieldˣ) (h : ∀ p : Spec A, coheight p = 1 →
      Scheme.ord (w : X.functionField) (f p) = 0) :
    ∃ a : Aˣ, affineChartFunctionFieldMap f (a : A) = w := by
  obtain ⟨a, ha⟩ := exists_affineCoordinate_of_nonneg_orders f w w.ne_zero
    (fun p hp => (h p hp).ge)
  obtain ⟨b, hb⟩ := exists_affineCoordinate_of_nonneg_orders f
    ((w : X.functionField)⁻¹) (inv_ne_zero w.ne_zero) (by
      intro p hp
      rw [Scheme.ord_inv, h p hp, neg_zero])
  have hab : a * b = 1 := (affineChartFunctionFieldMap_injective f) (by
    rw [map_mul, ha, hb, mul_inv_cancel₀ w.ne_zero, map_one])
  exact ⟨Units.mkOfMulEqOne a b hab, ha⟩

end Uniruledness.AppendixA
