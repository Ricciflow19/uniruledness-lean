import Uniruledness.AbelianCover.ScalarEulerLengthExact
import Uniruledness.AbelianCover.TorsionModuleFiniteLength
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Finite scalar Euler lengths for modules on proper intersections
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A finite module annihilated by an ideal whose quotient has finite
length itself has finite length. -/
theorem finiteModule_length_ne_top_of_annihilator_quotient
    (I : Ideal R) (hI : Module.length R (R ⧸ I) ≠ ⊤)
    (h : I ≤ Module.annihilator R M) : Module.length R M ≠ ⊤ := by
  let J := Module.annihilator R M
  let A := R ⧸ J
  let f : (R ⧸ I) →ₐ[R] A :=
    { Ideal.quotientMap J (RingHom.id R) h with
      commutes' := fun x => rfl }
  have hf : Function.Surjective f := Ideal.quotientMap_surjective (f := RingHom.id R) (H := h) (fun x => ⟨x,rfl⟩)
  have hFin : IsFiniteLength R A :=
    IsFiniteLength.of_surjective (f := f.toLinearMap) (Module.length_ne_top_iff.mp hI) hf
  have hLen : Module.length R A ≠ ⊤ := Module.length_ne_top_iff.mpr hFin
  have hLenA : Module.length A A ≠ ⊤ :=
    (Module.length_eq_of_surjective (R := A) (S := R) (M := A) Ideal.Quotient.mk_surjective) ▸ hLen
  letI : IsArtinianRing A := (isArtinianRing_iff_isFiniteLength A).mpr
    (Module.length_ne_top_iff.mp hLenA)
  letI : Module A M := Module.quotientAnnihilator
  letI : Module.Finite A M := Module.Finite.of_restrictScalars_finite R A M
  rw [Module.length_eq_of_surjective (R := A) (S := R) (M := M) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

/-- The scalar kernel and cokernel of a finite module killed by a
scalar have finite length if the two-scalar quotient of its ambient
Noetherian ring has finite length. -/
theorem scalarLengthsFinite_of_annihilated
    (b a : R) (hKill : ∀ x : M, b • x = 0)
    (hLen : Module.length R (R ⧸ Ideal.span ({b,a} : Set R)) ≠ ⊤) :
    scalarLengthsFinite a M := by
  let e : M →ₗ[R] M := scalarEnd a
  let I := Ideal.span ({b,a} : Set R)
  letI : Module.Finite R e.ker := Module.Finite.of_fg (IsNoetherian.noetherian e.ker)
  letI : Module.Finite R (M ⧸ e.range) := Module.Finite.quotient R e.range
  constructor
  · apply finiteModule_length_ne_top_of_annihilator_quotient I hLen
    apply Ideal.span_le.mpr
    intro d hd
    rcases Set.mem_insert_iff.mp hd with he | he
    · subst d
      apply Module.mem_annihilator.mpr
      intro x
      obtain ⟨y,rfl⟩ := e.range.mkQ_surjective x
      rw [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,hKill y]
      rfl
    · have he' := Set.mem_singleton_iff.mp he
      subst d
      apply Module.mem_annihilator.mpr
      intro x
      obtain ⟨y,rfl⟩ := e.range.mkQ_surjective x
      rw [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
  · apply finiteModule_length_ne_top_of_annihilator_quotient I hLen
    apply Ideal.span_le.mpr
    intro d hd
    rcases Set.mem_insert_iff.mp hd with he | he
    · subst d
      exact Module.mem_annihilator.mpr (fun x => Subtype.ext (hKill x.val))
    · have he' := Set.mem_singleton_iff.mp he
      subst d
      exact Module.mem_annihilator.mpr (fun x => Subtype.ext x.property)

end

end Uniruledness.AbelianCover
