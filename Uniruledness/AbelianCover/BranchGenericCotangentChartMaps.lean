import Uniruledness.AbelianCover.BranchAlgebraFractionField
import Uniruledness.AbelianCover.BranchRationalCotangentLocalization

/-!
# Compatible generic maps of a branch algebra and its localizations
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {K A B F L : Type u} [CommRing K] [CommRing A] [CommRing B] [Field F] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K F] [Algebra K L] [Algebra A B]
variable [Algebra A F] [Algebra B F] [Algebra F L]
variable [IsScalarTower K A B] [IsScalarTower K A F] [IsScalarTower K B F]
variable [IsScalarTower A B F] [IsScalarTower K F L]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate an affine character algebra in a specified generic field
while retaining the common coefficient algebra. -/
def branchGenericAlgHom (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) :
    BranchAlgebra s →ₐ[K] L where
  toRingHom := e.toRingHom.comp (branchAlgebraMap (algebraMap A F) s)
  commutes' k := by
    change e (branchAlgebraMap (algebraMap A F) s
      (algebraMap A (BranchAlgebra s) (algebraMap K A k))) = algebraMap K L k
    rw [branchAlgebraMap_algebraMap, e.commutes,
      ← IsScalarTower.algebraMap_apply K A F, ← IsScalarTower.algebraMap_apply K F L]

set_option backward.isDefEq.respectTransparency false in
theorem branchGenericAlgHom_algebraMap (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) (a : A) :
    branchGenericAlgHom (K := K) s e (algebraMap A (BranchAlgebra s) a) =
      algebraMap F L (algebraMap A F a) := by
  change e (branchAlgebraMap (algebraMap A F) s (algebraMap A (BranchAlgebra s) a)) = _
  rw [branchAlgebraMap_algebraMap, e.commutes]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchGenericAlgHom_basis (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) (a : CoverCharacter) (r : A) :
    branchGenericAlgHom (K := K) s e (branchBasis s a r) =
      e (branchBasis (algebraMap A F ∘ s) a (algebraMap A F r)) := by
  change e (branchAlgebraMap (algebraMap A F) s (branchBasis s a r)) = _
  rw [branchAlgebraMap_basis]

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two generic images agree after base change of the branch
coefficients, in the same character frame. -/
theorem branchGenericAlgHom_baseChange (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) :
    let t := algebraMap A B ∘ s
    let ht : algebraMap B F ∘ t = algebraMap A F ∘ s :=
      funext fun b => (IsScalarTower.algebraMap_apply A B F (s b)).symm
    let e' : BranchAlgebra (algebraMap B F ∘ t) ≃ₐ[F] L :=
      cast (congrArg (fun z => BranchAlgebra z ≃ₐ[F] L) ht.symm) e
    (branchGenericAlgHom (K := K) t e').comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) =
      branchGenericAlgHom (K := K) s e := by
  let g := algebraMap A B
  let h := algebraMap B F
  let t := g ∘ s
  let ht : h ∘ t = algebraMap A F ∘ s :=
    funext fun b => (IsScalarTower.algebraMap_apply A B F (s b)).symm
  let e' : BranchAlgebra (h ∘ t) ≃ₐ[F] L :=
    cast (congrArg (fun z => BranchAlgebra z ≃ₐ[F] L) ht.symm) e
  have hh : h.comp g = algebraMap A F := (IsScalarTower.algebraMap_eq A B F).symm
  apply AlgHom.ext
  intro x
  change e' (branchAlgebraMap h t (branchAlgebraMap g s x)) =
    e (branchAlgebraMap (algebraMap A F) s x)
  rw [branchAlgebraMap_comp_apply g h s]
  have hEval (m : A →+* F) (he : m = algebraMap A F) :
      (cast (congrArg (fun z => BranchAlgebra z ≃ₐ[F] L)
        (congrArg (fun n : A →+* F => n ∘ s) he.symm)) e) (branchAlgebraMap m s x) =
        e (branchAlgebraMap (algebraMap A F) s x) := by
    subst m
    rfl
  exact hEval (h.comp g) hh

end

end Uniruledness.AbelianCover
