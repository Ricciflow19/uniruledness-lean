import Uniruledness.AbelianCover.RationalCotangentCharacterEigenspaces

/-!
# Linear coordinates on the rational cotangent eigenspaces
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

variable {K F L : Type*} [Field K] [Field F] [Field L]
variable [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsGalois F L]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback to the separable extension field is injective on rational differentials. -/
theorem rationalCotangentPullback_injective {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F Ω[F⁄K]) :
    Function.Injective (KaehlerDifferential.map K K F L) := by
  let B := rationalCotangentBasis (L := L) b
  let f := KaehlerDifferential.map K K F L
  have hExpand (x : Ω[F⁄K]) : f x = ∑ i, algebraMap F L (b.repr x i) • B i := by
    calc
      _ = f (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, show B i = f (b i) from rationalCotangentBasis_apply b i]
        exact (IsScalarTower.algebraMap_smul L (b.repr x i) (f (b i))).symm
  have hCoord (x : Ω[F⁄K]) (i : ι) : B.repr (f x) i = algebraMap F L (b.repr x i) := by
    rw [hExpand]
    exact congrFun (Module.Basis.repr_sum_self B (fun j => algebraMap F L (b.repr x j))) i
  intro x y h
  apply b.ext_elem
  intro i
  apply (algebraMap F L).injective
  rw [← hCoord x i, ← hCoord y i, h]

/-- The common weight condition on all rational differential deck transforms. -/
def rationalCotangentEigenSubmodule (w : Gal(L/F) → L) : Submodule K Ω[L⁄K] where
  carrier := {x | ∀ σ, cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x = w σ • x}
  zero_mem' σ := by simp
  add_mem' {x y} hx hy σ := by
    change cotangentOfAlgHom (σ.restrictScalars K).toAlgHom (x + y) = w σ • (x + y)
    rw [map_add, hx σ, hy σ, smul_add]
  smul_mem' r x hx σ := by
    change cotangentOfAlgHom (σ.restrictScalars K).toAlgHom (r • x) = w σ • (r • x)
    rw [map_smul, hx σ, smul_comm]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero field eigenfunction identifies the corresponding rational
cotangent eigenspace with the base rational cotangent module. -/
def rationalCotangentEigenEquiv {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F Ω[F⁄K]) (w : Gal(L/F) → L) {y : L} (hy : y ≠ 0)
    (hY : ∀ σ, σ y = w σ * y) :
    Ω[F⁄K] ≃ₗ[K] rationalCotangentEigenSubmodule (K := K) w := by
  let p := (KaehlerDifferential.map K K F L).restrictScalars K
  let Q := rationalCotangentEigenSubmodule (K := K) w
  let q : Ω[F⁄K] →ₗ[K] Ω[L⁄K] :=
    { toFun := fun x => y • p x
      map_add' := fun x z => by rw [map_add, smul_add]
      map_smul' := fun r x => by rw [RingHom.id_apply, map_smul, smul_comm y r] }
  let q' : Ω[F⁄K] →ₗ[K] Q :=
    q.codRestrict Q fun x => (rationalCotangentEigen_iff_mul_base b w hy hY _).mpr ⟨x, rfl⟩
  refine LinearEquiv.ofBijective q' ⟨?_, ?_⟩
  · intro x z h
    apply rationalCotangentPullback_injective (L := L) b
    apply smul_right_injective Ω[L⁄K] hy
    exact congrArg Subtype.val h
  · intro z
    obtain ⟨x, hx⟩ := (rationalCotangentEigen_iff_mul_base b w hy hY z.val).mp z.property
    exact ⟨x, Subtype.ext hx.symm⟩

end

end Uniruledness.AbelianCover
