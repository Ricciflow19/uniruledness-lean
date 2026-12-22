import Uniruledness.AbelianCover.NestedSubmoduleQuotientLength

/-!
# Scalar quotient lengths are unchanged by finite-length lattice modifications
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If multiplication by a scalar is injective and a submodule has a
finite-length quotient, the scalar quotient has the same length on
that submodule and on the original module. -/
theorem scalarQuotient_length_eq_of_finiteCokernel (a : R) (B : Submodule R M)
    (ha : Function.Injective (fun x : M => a • x))
    (hfin : Module.length R (M ⧸ B) ≠ ⊤) :
    Module.length R (B ⧸ (a • (LinearMap.id : B →ₗ[R] B)).range) =
      Module.length R (M ⧸ (a • (LinearMap.id : M →ₗ[R] M)).range) := by
  let e : M →ₗ[R] M := a • LinearMap.id
  let d : B →ₗ[R] B := a • LinearMap.id
  let P := e.range
  let Q := Submodule.map e B
  have hQB : Q ≤ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact B.smul_mem a hx
  have hQP : Q ≤ P := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hd : Q.comap B.subtype = d.range := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact ⟨⟨y,hy⟩, Subtype.ext hxy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
  let E : M ≃ₗ[R] P := LinearEquiv.ofInjective e ha
  have hmap : Submodule.map E.toLinearMap B = Q.comap P.subtype := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,hxy⟩
      exact ⟨y,hy,Subtype.ext hxy⟩
  let G : (M ⧸ B) ≃ₗ[R] (P ⧸ Q.comap P.subtype) :=
    Submodule.Quotient.equiv B (Q.comap P.subtype) E hmap
  have h₁ := nestedSubmodule_quotient_length Q B hQB
  have h₂ := nestedSubmodule_quotient_length Q P hQP
  rw [hd] at h₁
  rw [← G.length_eq] at h₂
  apply ENat.add_left_injective_of_ne_top hfin
  calc
    Module.length R (B ⧸ d.range) + Module.length R (M ⧸ B) =
        Module.length R (M ⧸ Q) := h₁.symm
    _ = Module.length R (M ⧸ B) + Module.length R (M ⧸ P) := h₂
    _ = Module.length R (M ⧸ P) + Module.length R (M ⧸ B) := add_comm _ _

end

end Uniruledness.AbelianCover
