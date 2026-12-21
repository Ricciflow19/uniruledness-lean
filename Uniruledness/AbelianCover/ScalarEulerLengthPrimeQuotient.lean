import Uniruledness.AbelianCover.ScalarEulerLengthFinite

/-!
# Euler lengths on prime quotients and finite-length modules
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The kernel and cokernel of an endomorphism of a finite-length
module have the same length. -/
theorem scalarEulerLength_eq_zero_of_finiteLength (a : R)
    (hM : Module.length R M ≠ ⊤) : scalarEulerLength (M := M) a = 0 := by
  let e : M →ₗ[R] M := scalarEnd a
  let P := e.range
  let K := e.ker
  let f : M →ₗ[R] P := e.codRestrict P (fun x => ⟨x,rfl⟩)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,Subtype.ext hy⟩
  have he : Function.Exact K.subtype f := by
    rw [LinearMap.exact_iff]
    rw [Submodule.range_subtype]
    ext x
    exact Subtype.ext_iff
  have h1 := Module.length_eq_add_of_exact K.subtype f Subtype.val_injective hf he
  have h2 := Module.length_eq_add_of_exact P.subtype P.mkQ Subtype.val_injective P.mkQ_surjective
    (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ,Submodule.range_subtype]))
  have hP : Module.length R P ≠ ⊤ := Module.length_ne_top_iff.mpr
    ((Module.length_ne_top_iff.mp hM).of_injective (f := P.subtype) Subtype.val_injective)
  have h : Module.length R K = Module.length R (M ⧸ P) :=
    ENat.add_left_injective_of_ne_top hP (h1.symm.trans (h2.trans (add_comm _ _)))
  rw [scalarEulerLength]
  change ((Module.length R (M ⧸ P)).toNat : ℤ) - ((Module.length R K).toNat : ℤ) = 0
  rw [h,sub_self]

/-- A maximal prime quotient has ordinary composition length one. -/
theorem maximalIdeal_quotient_length_one (p : Ideal R) [p.IsMaximal] :
    Module.length R (R ⧸ p) = 1 := by
  letI := Ideal.Quotient.field p
  rw [Module.length_eq_of_surjective (R := R ⧸ p) (S := R) Ideal.Quotient.mk_surjective]
  exact Module.length_eq_one _ _

/-- On a prime quotient, scalar multiplication by an element outside
the prime has zero kernel and cokernel length equal to its ordinary
principal order in the quotient domain. -/
theorem scalarEulerLength_primeQuotient (p : Ideal R) [p.IsPrime] (a : R)
    (ha : a ∉ p) :
    scalarEulerLength (M := R ⧸ p) a = ((Ring.ord (R ⧸ p) (Ideal.Quotient.mk p a)).toNat : ℤ) := by
  let A := R ⧸ p
  let e : A →ₗ[R] A := scalarEnd a
  let z := Ideal.Quotient.mk p a
  have hz : z ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hInj : Function.Injective e := by
    intro x y he
    change a • x = a • y at he
    change z * x = z * y at he
    exact mul_left_cancel₀ hz he
  have hKer : e.ker = ⊥ := LinearMap.ker_eq_bot.mpr hInj
  have hRange : e.range = (Ideal.span {z} : Submodule A A).restrictScalars R := by
    ext x
    change (∃ y : A, z * y = x) ↔ x ∈ Ideal.span {z}
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,mul_comm _ _⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,mul_comm _ _⟩
  have hCoker : Module.length R (A ⧸ e.range) = Ring.ord A z := by
    rw [hRange]
    change Module.length R (A ⧸ Ideal.span {z}) = Module.length A (A ⧸ Ideal.span {z})
    exact Module.length_eq_of_surjective (R := A) (S := R) Ideal.Quotient.mk_surjective
  have hK : Module.length R e.ker = 0 := by
    rw [hKer]
    exact Module.length_eq_zero
  change ((Module.length R (A ⧸ e.range)).toNat : ℤ) - ((Module.length R e.ker).toNat : ℤ) = _
  rw [hCoker,hK]
  rfl

end

end Uniruledness.AbelianCover
