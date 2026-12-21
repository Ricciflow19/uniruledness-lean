import Mathlib.RingTheory.Length

/-!
# Length additivity for nested submodules
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The quotient by a smaller submodule has length equal to the length
of the larger submodule modulo the smaller, plus the length of the
quotient by the larger. -/
theorem nestedSubmodule_quotient_length (P Q : Submodule R M) (h : P ≤ Q) :
    Module.length R (M ⧸ P) =
      Module.length R (Q ⧸ P.comap Q.subtype) + Module.length R (M ⧸ Q) := by
  let P' := P.comap Q.subtype
  let i : Q ⧸ P' →ₗ[R] M ⧸ P := P'.mapQ P Q.subtype le_rfl
  let q : M ⧸ P →ₗ[R] M ⧸ Q := P.mapQ Q LinearMap.id (by simpa using h)
  have hi : Function.Injective i := by
    intro x y hxy
    obtain ⟨a,rfl⟩ := P'.mkQ_surjective x
    obtain ⟨b,rfl⟩ := P'.mkQ_surjective y
    apply (Submodule.Quotient.eq P').mpr
    change ((a : M) - (b : M)) ∈ P
    exact (Submodule.Quotient.eq P).mp hxy
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := Q.mkQ_surjective x
    exact ⟨P.mkQ a,rfl⟩
  have he : Function.Exact i q := by
    rw [LinearMap.exact_iff]
    have hcomp : i ∘ₛₗ P'.mkQ = P.mkQ ∘ₛₗ Q.subtype :=
      Submodule.mapQ_mkQ P' P Q.subtype
    have hr : i.range = Submodule.map P.mkQ Q := by
      rw [← LinearMap.range_comp_of_range_eq_top (f := P'.mkQ) i
        (LinearMap.range_eq_top.mpr P'.mkQ_surjective), hcomp, LinearMap.range_comp,
        Submodule.range_subtype]
    rw [Submodule.ker_mapQ, Submodule.comap_id, hr]
  exact Module.length_eq_add_of_exact i q hi hq he

end

end Uniruledness.AbelianCover
