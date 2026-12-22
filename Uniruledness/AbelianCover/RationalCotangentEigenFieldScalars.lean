import Uniruledness.AbelianCover.RationalCotangentEigenLinearEquiv

/-!
# The rational cotangent character lattices over the base function field
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable {K F L : Type u} [Field K] [Field F] [Field L]
variable [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsGalois F L]

/-- Weight equations are stable under multiplication by rational functions
from the base, since the deck operators fix the base field. -/
def rationalCotangentFieldEigenSubmodule (w : Gal(L/F) → L) : Submodule F Ω[L⁄K] where
  carrier := {x | ∀ σ, cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x = w σ • x}
  zero_mem' σ := by simp
  add_mem' {x y} hx hy σ := by
    change cotangentOfAlgHom (σ.restrictScalars K).toAlgHom (x + y) = w σ • (x + y)
    rw [map_add, hx σ, hy σ, smul_add]
  smul_mem' r x hx σ := by
    change cotangentOfAlgHom (σ.restrictScalars K).toAlgHom (r • x) = w σ • (r • x)
    rw [← IsScalarTower.algebraMap_smul L r x, cotangentOfAlgHom_smul]
    change σ (algebraMap F L r) • cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x =
      w σ • (algebraMap F L r • x)
    rw [σ.commutes, hx σ, smul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a rational character generator intertwines the
ordinary differential module and the weight space over the base field. -/
def rationalCotangentFieldEigenEquiv {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F Ω[F⁄K]) (w : Gal(L/F) → L) {y : L} (hy : y ≠ 0)
    (hY : ∀ σ, σ y = w σ * y) :
    Ω[F⁄K] ≃ₗ[F] rationalCotangentFieldEigenSubmodule (K := K) w := by
  let f := KaehlerDifferential.map K K F L
  let p : Ω[F⁄K] →ₗ[F] Ω[L⁄K] := y • f
  let q := p.codRestrict (rationalCotangentFieldEigenSubmodule (K := K) w)
    (fun x => (rationalCotangentEigen_iff_mul_base b w hy hY _).mpr ⟨x, rfl⟩)
  refine LinearEquiv.ofBijective q ⟨?_, ?_⟩
  · intro u v h
    apply rationalCotangentPullback_injective (L := L) b
    apply smul_right_injective Ω[L⁄K] hy
    exact congrArg Subtype.val h
  · intro x
    obtain ⟨u, hu⟩ := (rationalCotangentEigen_iff_mul_base b w hy hY x.val).mp x.property
    exact ⟨u, Subtype.ext hu.symm⟩

end

end Uniruledness.AbelianCover
