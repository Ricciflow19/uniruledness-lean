import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Finite-length torsion modules in dimension one
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A finite module over a Noetherian domain of dimension at most one,
annihilated by a nonzero scalar, has finite composition length. -/
theorem finiteModule_length_ne_top_of_annihilated (b : R) (hb : b ≠ 0)
    (hkill : ∀ x : M, b • x = 0) : Module.length R M ≠ ⊤ := by
  let A := R ⧸ Ideal.span {b}
  have hA : Module.length R A ≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr hb)
  have hAA : Module.length R A = Module.length A A :=
    Module.length_eq_of_surjective (R := A) (S := R) (M := A) Ideal.Quotient.mk_surjective
  letI : IsArtinianRing A := (isArtinianRing_iff_isFiniteLength A).mpr
    (Module.length_ne_top_iff.mp (hAA ▸ hA))
  let N := Submodule.torsionBy R M b
  let E : N ≃ₗ[R] M := LinearEquiv.ofBijective N.subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, (Submodule.mem_torsionBy_iff b x).mpr (hkill x)⟩, rfl⟩⟩
  letI : Module.Finite R N := Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  letI : Module.Finite A N := Module.Finite.of_restrictScalars_finite R A N
  have hlen : Module.length R N = Module.length A N :=
    Module.length_eq_of_surjective (R := A) (S := R) (M := N) Ideal.Quotient.mk_surjective
  rw [← E.length_eq, hlen]
  exact Module.length_ne_top

end

end Uniruledness.AbelianCover
