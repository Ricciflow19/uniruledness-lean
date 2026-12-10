import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Uniruledness.AbelianCover.CotangentAlgebraMaps

/-!
# Deck action on the rational cotangent module of a separable extension
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct
open scoped BigOperators

noncomputable section

variable {K F L : Type*} [CommRing K] [Field F] [Field L]
variable [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

set_option backward.isDefEq.respectTransparency false in
private theorem cotangentOfAlgebraMap_apply (x : Ω[F⁄K]) :
    cotangentOfAlgHom (IsScalarTower.toAlgHom K F L) x =
      KaehlerDifferential.map K K F L x := by
  let a := IsScalarTower.toAlgHom K F L
  let E : Ω[F⁄K] →ₗ[F] Ω[L⁄K] :=
    { toFun := cotangentOfAlgHom a
      map_add' := map_add (cotangentOfAlgHom a)
      map_smul' := fun r y => by
        rw [RingHom.id_apply, cotangentOfAlgHom_smul]
        exact IsScalarTower.algebraMap_smul L r ((cotangentOfAlgHom a) y) }
  have he : E = KaehlerDifferential.map K K F L := by
    apply Derivation.liftKaehlerDifferential_unique
    apply DFunLike.ext
    intro y
    change (E (D K F y)) = (KaehlerDifferential.map K K F L) (D K F y)
    rw [show E (D K F y) = cotangentOfAlgHom a (D K F y) from rfl,
      cotangentOfAlgHom_D, map_D]
    rfl
  exact DFunLike.congr_fun he x

set_option backward.isDefEq.respectTransparency false in
/-- An automorphism over the base field fixes rational cotangent
differentials pulled back from that field. -/
theorem rationalCotangentDeck_fixes_base (σ : L ≃ₐ[F] L) (x : Ω[F⁄K]) :
    cotangentOfAlgHom (σ.restrictScalars K).toAlgHom (KaehlerDifferential.map K K F L x) =
      KaehlerDifferential.map K K F L x := by
  let τ := (σ.restrictScalars K).toAlgHom
  let a := IsScalarTower.toAlgHom K F L
  have h : τ.comp a = a := AlgHom.ext (fun r => σ.commutes r)
  have he := congrArg cotangentOfAlgHom h
  rw [cotangentOfAlgHom_comp] at he
  rw [← cotangentOfAlgebraMap_apply]
  exact DFunLike.congr_fun he x

variable [Algebra.IsSeparable F L] {ι : Type*}

/-- The basis of rational differentials obtained by extending scalars
from a basis of the base function field. -/
def rationalCotangentBasis (b : Module.Basis ι F Ω[F⁄K]) : Module.Basis ι L Ω[L⁄K] := by
  letI := Algebra.FormallyEtale.of_isSeparable F L
  exact (b.baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L)

set_option backward.isDefEq.respectTransparency false in
theorem rationalCotangentBasis_apply (b : Module.Basis ι F Ω[F⁄K]) (i : ι) :
    rationalCotangentBasis (L := L) b i = KaehlerDifferential.map K K F L (b i) := by
  letI := Algebra.FormallyEtale.of_isSeparable F L
  rw [rationalCotangentBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]

theorem rationalCotangentDeck_basis (σ : L ≃ₐ[F] L) (b : Module.Basis ι F Ω[F⁄K]) (i : ι) :
    cotangentOfAlgHom (σ.restrictScalars K).toAlgHom (rationalCotangentBasis (L := L) b i) =
      rationalCotangentBasis (L := L) b i := by
  rw [rationalCotangentBasis_apply, rationalCotangentDeck_fixes_base]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a rational cotangent basis pulled back from the base field, deck
pullback acts only on the coefficients in the extension field. -/
theorem rationalCotangentDeck_coordinates [Fintype ι] (σ : L ≃ₐ[F] L)
    (b : Module.Basis ι F Ω[F⁄K]) (x : Ω[L⁄K]) (i : ι) :
    (rationalCotangentBasis (L := L) b).repr (cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x) i =
      σ ((rationalCotangentBasis (L := L) b).repr x i) := by
  classical
  let B := rationalCotangentBasis (L := L) b
  let τ := (σ.restrictScalars K).toAlgHom
  let G := cotangentOfAlgHom τ
  let l : Ω[L⁄K] →ₗ[L] L := (Finsupp.lapply i).comp B.repr.toLinearMap
  change l (G x) = σ (l x)
  calc
    _ = l (G (∑ j, B.repr x j • B j)) := by rw [B.sum_repr]
    _ = σ (l (∑ j, B.repr x j • B j)) := by
      rw [map_sum, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change l (G (B.repr x j • B j)) = σ (l (B.repr x j • B j))
      rw [show G (B.repr x j • B j) = σ (B.repr x j) • B j by
        rw [cotangentOfAlgHom_smul, rationalCotangentDeck_basis]; rfl]
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
      change _ * (B.repr (B j) i) = _ * σ (B.repr (B j) i)
      rw [Module.Basis.repr_self_apply]
      by_cases h : j = i <;> simp [h]
    _ = _ := by rw [B.sum_repr]

end

end Uniruledness.AbelianCover
