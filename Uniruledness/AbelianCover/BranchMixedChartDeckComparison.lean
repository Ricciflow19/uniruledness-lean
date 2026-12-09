import Uniruledness.AbelianCover.BranchMixedChartRootCoordinates
import Uniruledness.AbelianCover.BranchRelabeledDeckPairing
import Uniruledness.AbelianCover.CubicRootDeckDifferentials

/-!
# Conjugating the character action to the mixed normalization charts
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {A : Type*} [CommRing A]

private theorem mixedRootCharacterPair (π : Equiv.Perm (Fin 4)) (g : CoverCharacter) (i : Fin 3) :
    (∑ j, (branchCharacterRelabel π).symm (branchCoordinateCharacter i) j * g j) = branchDeckRelabel π g i := by
  have h := (branchCharacterRelabel_deckPairing π ((branchCharacterRelabel π).symm (branchCoordinateCharacter i)) g).symm
  rw [AddEquiv.apply_symm_apply] at h
  change (∑ j, (Pi.single i 1 : CoverCharacter) j * branchDeckRelabel π g j) = _ at h
  rw [h, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_apply, hji, Ne.symm hji]
  · simp

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The deck action in the original character basis becomes the scaling
of the local numerator-to-denominator roots in the mixed cubic algebra. -/
theorem branchMixedModelDeck_eq (s : Fin 4 → A) (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (ξ : A) (hξ : ξ ^ 3 = 1) (g : CoverCharacter) (D : BranchAlgebra s →ₐ[A] BranchAlgebra s)
    (hD : ∀ a r, D (branchBasis s a r) = branchBasis s a (ξ ^ ((∑ j, a j * g j) : ZMod 3).val * r)) :
    let E := branchMixedModelEquiv s π v hv
    E.toAlgHom.comp (D.comp E.symm.toAlgHom) =
      cubicRootScale (branchLocalRatio (s ∘ π) v) (fun i => ξ ^ (branchDeckRelabel π g i).val)
        (fun i => by rw [← pow_mul, mul_comm (branchDeckRelabel π g i).val 3, pow_mul, hξ, one_pow]) := by
  let E := branchMixedModelEquiv s π v hv
  let b := branchLocalRatio (s ∘ π) v
  apply cubicRootHom_ext
  intro i
  let c := (branchCharacterRelabel π).symm (branchCoordinateCharacter i)
  let t := ξ ^ (branchDeckRelabel π g i).val
  change E (D (E.symm (cubicRoot b i))) =
    cubicRootScale b (fun j => ξ ^ (branchDeckRelabel π g j).val) _ (cubicRoot b i)
  rw [cubicRootScale_root]
  have hCoord : E.symm (cubicRoot b i) = branchBasis s c (↑v⁻¹ : A) := by
    rw [branchMixedModelEquiv_symm_root]
    apply (branchAlgebraRelabelEquiv s π).injective
    rw [AlgEquiv.apply_symm_apply, branchAlgebraRelabelEquiv_basis]
    change branchBasis (s ∘ π) (branchCoordinateCharacter i) (↑v⁻¹ : A) =
      branchBasis (s ∘ π) (branchCharacterRelabel π c) (↑v⁻¹ : A)
    rw [show branchCharacterRelabel π c = branchCoordinateCharacter i from (branchCharacterRelabel π).apply_symm_apply _]
  have hMul : branchBasis s c (t * (↑v⁻¹ : A)) = t • branchBasis s c (↑v⁻¹ : A) := by
    apply (branchAlgebraCoordinates s).injective
    rw [map_smul]
    change Finsupp.single c (t * (↑v⁻¹ : A)) = t • (Finsupp.single c (↑v⁻¹ : A) : CoverCharacter →₀ A)
    rw [Finsupp.smul_single, smul_eq_mul]
  rw [hCoord, hD, show (∑ j, c j * g j) = branchDeckRelabel π g i from mixedRootCharacterPair π g i]
  change E (branchBasis s c (t * (↑v⁻¹ : A))) = algebraMap A (CubicRootAlgebra b) t * cubicRoot b i
  rw [hMul, map_smul, ← hCoord, AlgEquiv.apply_symm_apply]
  exact Algebra.smul_def t (cubicRoot b i)

end

end Uniruledness.AbelianCover
