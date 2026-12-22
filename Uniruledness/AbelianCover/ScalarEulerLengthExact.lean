import Uniruledness.AbelianCover.ScalarEulerLength

/-!
# Additivity and invariance of scalar Euler length
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R : Type*} [CommRing R]
variable (a : R) (M : Type*) [AddCommGroup M] [Module R M]

/-- Both lengths used in the scalar Euler characteristic are finite. -/
def scalarLengthsFinite : Prop :=
  Module.length R (M ⧸ (scalarEnd a : M →ₗ[R] M).range) ≠ ⊤ ∧
    Module.length R (scalarEnd a : M →ₗ[R] M).ker ≠ ⊤

variable {M} {N : Type*} [AddCommGroup N] [Module R N]

/-- Kernel and cokernel lengths of scalar multiplication are
invariant under a linear equivalence. -/
theorem scalarLengths_linearEquiv (e : M ≃ₗ[R] N) :
    Module.length R (M ⧸ (scalarEnd a : M →ₗ[R] M).range) =
      Module.length R (N ⧸ (scalarEnd a : N →ₗ[R] N).range) ∧
    Module.length R (scalarEnd a : M →ₗ[R] M).ker =
      Module.length R (scalarEnd a : N →ₗ[R] N).ker := by
  let f := e.toLinearMap
  let d : M →ₗ[R] M := scalarEnd a
  let t : N →ₗ[R] N := scalarEnd a
  have hd : d.range.map f = t.range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      refine ⟨e y,?_⟩
      change a • e y = e (a • y)
      rw [e.map_smul]
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨d z,⟨z,rfl⟩,by change e (a • z) = a • e z; rw [e.map_smul]⟩
  have hk : d.ker.map f = t.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change a • y = 0 at hy
      change a • e y = 0
      rw [← e.map_smul,hy,map_zero]
    · intro hx
      obtain ⟨y,rfl⟩ := e.surjective x
      refine ⟨y,?_,rfl⟩
      change a • e y = 0 at hx
      change a • y = 0
      apply e.injective
      rw [e.map_smul,map_zero,hx]
  have hTop : Submodule.map f (⊤ : Submodule R M) = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  have hKer : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  constructor
  · have h := submoduleIntervalLength_map f d.range (⊤ : Submodule R M)
    rw [hKer,sup_bot_eq,hd,hTop,submoduleIntervalLength_top,submoduleIntervalLength_top] at h
    exact h
  · have h := submoduleIntervalLength_map f (⊥ : Submodule R M) d.ker
    rw [hKer,bot_sup_eq,Submodule.map_bot,hk,submoduleIntervalLength_bot,submoduleIntervalLength_bot] at h
    exact h

/-- Finiteness of scalar kernel and cokernel lengths is invariant under
linear equivalence. -/
theorem scalarLengthsFinite_linearEquiv (e : M ≃ₗ[R] N) :
    scalarLengthsFinite a M ↔ scalarLengthsFinite a N := by
  obtain ⟨hc,hk⟩ := scalarLengths_linearEquiv a e
  rw [scalarLengthsFinite,scalarLengthsFinite,hc,hk]

/-- The Euler length of scalar multiplication is invariant under
linear equivalence. -/
theorem scalarEulerLength_linearEquiv (e : M ≃ₗ[R] N) :
    scalarEulerLength (M := M) a = scalarEulerLength (M := N) a := by
  obtain ⟨hc,hk⟩ := scalarLengths_linearEquiv a e
  rw [scalarEulerLength,scalarEulerLength,hc,hk]

/-- Scalar Euler length is additive for a submodule and its quotient
when all three kernel and cokernel lengths are finite. -/
theorem scalarEulerLength_add_submodule (B : Submodule R M)
    (hM : scalarLengthsFinite a M) (hB : scalarLengthsFinite a B)
    (hQ : scalarLengthsFinite a (M ⧸ B)) :
    scalarEulerLength (M := M) a =
      scalarEulerLength (M := B) a + scalarEulerLength (M := M ⧸ B) a := by
  obtain ⟨hcM,hkM⟩ := hM
  obtain ⟨hcB,hkB⟩ := hB
  obtain ⟨hcQ,hkQ⟩ := hQ
  have h := congrArg ENat.toNat (scalarLengthBalance a B)
  rw [ENat.toNat_add (fun he => (ENat.add_eq_top.mp he).elim hcB hcQ) hkM,
    ENat.toNat_add hcB hcQ,
    ENat.toNat_add (fun he => (ENat.add_eq_top.mp he).elim hcM hkB) hkQ,
    ENat.toNat_add hcM hkB] at h
  unfold scalarEulerLength
  omega

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- The additive invariant for scalar multiplication satisfies the
short exact sequence formula for finite kernel and cokernel lengths. -/
theorem scalarEulerLength_add_of_exact
    (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hExact : Function.Exact f g)
    (hM : scalarLengthsFinite a M) (hN : scalarLengthsFinite a N) (hP : scalarLengthsFinite a P) :
    scalarEulerLength (M := M) a = scalarEulerLength (M := N) a + scalarEulerLength (M := P) a := by
  let B := f.range
  let e : N ≃ₗ[R] B := LinearEquiv.ofInjective f hf
  have hKer : g.ker = B := LinearMap.exact_iff.mp hExact
  let E : (M ⧸ B) ≃ₗ[R] P := hKer ▸ LinearMap.quotKerEquivOfSurjective g hg
  have hB := (scalarLengthsFinite_linearEquiv a e).mp hN
  have hQ := (scalarLengthsFinite_linearEquiv a E).mpr hP
  rw [scalarEulerLength_add_submodule a B hM hB hQ,
    ← scalarEulerLength_linearEquiv a e,scalarEulerLength_linearEquiv a E]

end

end Uniruledness.AbelianCover
