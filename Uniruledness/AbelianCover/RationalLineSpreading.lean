import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Spreading a dominant rational line over a finitely generated coefficient algebra
-/

namespace Uniruledness.AbelianCover

noncomputable section

open Polynomial

variable {K E R : Type*} [Field K] [Field E] [Algebra K E]
  [CommRing R] [Algebra K R]

private def coefficientSupport (p : Polynomial E) : Finset E := by
  classical
  exact p.support.image p.coeff

private theorem polynomial_over_subalgebra (A : Subalgebra K E) (p : Polynomial E)
    (hp : (↑(coefficientSupport p) : Set E) ⊆ (A : Set E)) :
    ∃ q : Polynomial A, q.map A.val.toRingHom = p := by
  classical
  refine ⟨∑ n ∈ p.support.attach, Polynomial.monomial n.val
    (⟨p.coeff n.val, hp (Finset.mem_image.mpr ⟨n.val, n.property, rfl⟩)⟩ : A), ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, AlgHom.toRingHom_eq_coe]
  change (∑ n ∈ p.support.attach, Polynomial.monomial n.val (p.coeff n.val)) = p
  exact (Finset.sum_attach p.support (fun n => Polynomial.monomial n (p.coeff n))).trans
    p.sum_monomial_eq

set_option maxRecDepth 3072 in
set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite type algebra injected into the rational functions of a line
already injects into a principal affine open of a line over a finitely
generated coefficient subalgebra. The injection into the original function
field factors through that same affine open. -/
theorem rationalLine_spread_with_polynomialMap [Algebra.FiniteType K R] (f : R →ₐ[K] RatFunc E)
    (hf : Function.Injective f) :
    ∃ (A : Subalgebra K E) (_ : Algebra.FiniteType K A) (d : Polynomial A), d ≠ 0 ∧
      ∃ (g : R →ₐ[K] Localization.Away d) (j : Localization.Away d →ₐ[K] RatFunc E),
        Function.Injective g ∧ Function.Injective j ∧ j.comp g = f ∧
        ∀ p : Polynomial A, j (algebraMap (Polynomial A) (Localization.Away d) p) =
          algebraMap (Polynomial E) (RatFunc E) (p.map A.val.toRingHom) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType K R).out
  let p (r : R) := (f r).num
  let q (r : R) := (f r).denom
  let S := s.biUnion fun r => coefficientSupport (p r) ∪ coefficientSupport (q r)
  let A := Algebra.adjoin K (↑S : Set E)
  have hp (r : s) : (↑(coefficientSupport (p r)) : Set E) ⊆ (A : Set E) := by
    intro x hx
    exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨r.val, r.property, Finset.mem_union_left _ hx⟩)
  have hq (r : s) : (↑(coefficientSupport (q r)) : Set E) ⊆ (A : Set E) := by
    intro x hx
    exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨r.val, r.property, Finset.mem_union_right _ hx⟩)
  choose p' hp' using fun r : s => polynomial_over_subalgebra A (p r) (hp r)
  choose q' hq' using fun r : s => polynomial_over_subalgebra A (q r) (hq r)
  let d := s.attach.prod q'
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ h => by
    have hz := hq' r
    rw [h, Polynomial.map_zero] at hz
    exact (RatFunc.denom_ne_zero (f r)) hz.symm
  let φ : Polynomial A →ₐ[K] RatFunc E :=
    (IsScalarTower.toAlgHom K (Polynomial E) (RatFunc E)).comp (Polynomial.mapAlgHom A.val)
  have hφ : Function.Injective φ :=
    (RatFunc.algebraMap_injective E).comp (Polynomial.map_injective _ Subtype.val_injective)
  have hUnit : IsUnit (φ d) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hφ).mpr hd)
  let j : Localization.Away d →ₐ[K] RatFunc E :=
    IsLocalization.Away.liftAlgHom d (f := φ) hUnit
  have hJ (v : Polynomial A) : j (algebraMap (Polynomial A) (Localization.Away d) v) = φ v :=
    IsLocalization.Away.lift_eq d hUnit v
  have hj : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) j.toRingHom).mpr
    intro x y
    change _ = _ ↔ j (algebraMap (Polynomial A) (Localization.Away d) x) =
      j (algebraMap (Polynomial A) (Localization.Away d) y)
    rw [hJ, hJ]
    exact ⟨fun h => (hJ x).symm.trans ((congrArg j h).trans (hJ y)), fun h => congrArg _ (hφ h)⟩
  have hgen (r : R) (hr : r ∈ s) : f r ∈ j.range := by
    let v : s := ⟨r, hr⟩
    let i := algebraMap (Polynomial A) (Localization.Away d)
    have hunit : IsUnit (i (q' v)) :=
      isUnit_of_dvd_unit (map_dvd i (Finset.dvd_prod_of_mem q' (Finset.mem_attach s v)))
        (IsLocalization.Away.algebraMap_isUnit d)
    let u := hunit.unit
    refine ⟨i (p' v) * ↑u⁻¹, ?_⟩
    have hu : j (u : Localization.Away d) = φ (q' v) := by
      rw [IsUnit.unit_spec, hJ]
    have huInv : j (↑u⁻¹ : Localization.Away d) = (φ (q' v))⁻¹ := by
      rw [← hu]
      exact (Units.val_inv_eq_inv_val (Units.map j.toMonoidHom u))
    rw [map_mul]
    change j (algebraMap (Polynomial A) (Localization.Away d) (p' v)) *
      j (↑u⁻¹ : Localization.Away d) = f r
    rw [hJ, huInv, ← div_eq_mul_inv]
    change algebraMap (Polynomial E) (RatFunc E) ((p' v).map A.val.toRingHom) /
      algebraMap (Polynomial E) (RatFunc E) ((q' v).map A.val.toRingHom) = f r
    rw [hp', hq']
    exact RatFunc.num_div_denom (f r)
  have hRange : f.range ≤ j.range := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨r, hr, rfl⟩
    exact hgen r hr
  let e := AlgEquiv.ofInjective j hj
  let g := e.symm.toAlgHom.comp (f.codRestrict j.range fun r => hRange ⟨r, rfl⟩)
  have hg (r : R) : j (g r) = f r :=
    congrArg Subtype.val (e.apply_symm_apply (f.codRestrict j.range (fun r => hRange ⟨r, rfl⟩) r))
  exact ⟨A, Algebra.FiniteType.adjoin_of_finite S.finite_toSet, d, hd, g, j,
    fun x y h => hf ((hg x).symm.trans ((congrArg j h).trans (hg y))), hj, AlgHom.ext hg, hJ⟩

theorem rationalLine_spread [Algebra.FiniteType K R] (f : R →ₐ[K] RatFunc E)
    (hf : Function.Injective f) :
    ∃ (A : Subalgebra K E) (_ : Algebra.FiniteType K A) (d : Polynomial A), d ≠ 0 ∧
      ∃ (g : R →ₐ[K] Localization.Away d) (j : Localization.Away d →ₐ[K] RatFunc E),
        Function.Injective g ∧ Function.Injective j ∧ j.comp g = f := by
  obtain ⟨A, hA, d, hd, g, j, hg, hj, he, _⟩ := rationalLine_spread_with_polynomialMap f hf
  exact ⟨A, hA, d, hd, g, j, hg, hj, he⟩

end

end Uniruledness.AbelianCover
