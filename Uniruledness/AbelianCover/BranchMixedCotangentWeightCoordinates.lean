import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.BranchMixedChartDeckComparison
import Uniruledness.AbelianCover.CotangentAlgebraEquivalences
import Uniruledness.AbelianCover.CubicRootCoordinateCharacters

/-!
# Reading the global deck character in mixed cotangent coordinates
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

private theorem branchCoordinatePair (g : CoverCharacter) (i : Fin 3) :
    (∑ j, branchCoordinateCharacter i j * g j) = g i := by
  unfold branchCoordinateCharacter
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- Every deck element of the mixed coordinates comes from a unique
deck element in the original character coordinates. -/
theorem branchDeckRelabel_bijective (π : Equiv.Perm (Fin 4)) :
    Function.Bijective (branchDeckRelabel π) := by
  apply Finite.injective_iff_bijective.mp
  intro g h hg
  funext i
  have he := congrArg (fun e : CoverCharacter => ∑ j, branchCharacterRelabel π
    (branchCoordinateCharacter i) j * e j) hg
  rw [branchCharacterRelabel_deckPairing, branchCharacterRelabel_deckPairing,
    branchCoordinatePair, branchCoordinatePair] at he
  exact he

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A differential of an original deck character becomes a
differential of the relabeled character in the mixed root coordinates. -/
theorem branchMixedCotangent_weightCoordinates (s : Fin 4 → A) (π : Equiv.Perm (Fin 4))
    (v : Aˣ) (hv : s (π 3) = (v : A)) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (D : CoverCharacter → BranchAlgebra s →ₐ[A] BranchAlgebra s)
    (hD : ∀ g a r, D g (branchBasis s a r) =
      branchBasis s a (algebraMap K A (ξ ^ (∑ j : Fin 3, a j * g j).val) * r))
    (a : CoverCharacter) (x : Ω[BranchAlgebra s⁄K])
    (hx : ∀ g, cotangentOfAlgHom ((D g).restrictScalars K) x =
      ξ ^ (∑ j : Fin 3, a j * g j).val • x) :
    let b := branchLocalRatio (s ∘ π) v
    let E := (branchMixedModelEquiv s π v hv).restrictScalars K
    let y := cotangentOfAlgEquiv E x
    ∀ i, cotangentOfAlgHom ((cubicRootCoordinateScale b hξ i).restrictScalars K) y =
      algebraMap K (CubicRootAlgebra b) (ξ ^ (branchCharacterRelabel π a i).val) • y := by
  let b := branchLocalRatio (s ∘ π) v
  let P := CubicRootAlgebra b
  let E := branchMixedModelEquiv s π v hv
  let E' := E.restrictScalars K
  let y := cotangentOfAlgEquiv E' x
  change ∀ i : Fin 3, cotangentOfAlgHom ((cubicRootCoordinateScale b hξ i).restrictScalars K) y =
    algebraMap K P (ξ ^ (branchCharacterRelabel π a i).val) • y
  intro i
  obtain ⟨g, hg⟩ := (branchDeckRelabel_bijective π).surjective (Pi.single i 1)
  have hw : (∑ j : Fin 3, a j * g j) = branchCharacterRelabel π a i := by
    rw [← branchCharacterRelabel_deckPairing π a g, hg, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hCube : (algebraMap K A ξ) ^ 3 = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
  have h := branchMixedModelDeck_eq s π v hv (algebraMap K A ξ) hCube g (D g)
    (fun b r => by rw [hD, map_pow])
  dsimp only at h
  have hScale (j : Fin 3) : algebraMap K A ξ ^ (branchDeckRelabel π g j).val =
      if j = i then algebraMap K A ξ else 1 := by
    rw [hg]
    by_cases he : j = i
    · subst j
      simp [show (1 : ZMod 3).val = 1 by decide]
    · simp [Pi.single_eq_of_ne he, he]
  let T := cubicRootCoordinateScale b hξ i
  have he (u : BranchAlgebra s) : E (D g u) = T (E u) := by
    have hs := DFunLike.congr_fun h (E u)
    change E (D g (E.symm (E u))) = _ at hs
    rw [AlgEquiv.symm_apply_apply] at hs
    refine hs.trans (DFunLike.congr_fun ?_ (E u))
    unfold T cubicRootCoordinateScale
    apply cubicRootHom_ext
    intro j
    rw [cubicRootScale_root, cubicRootScale_root, hScale j]
  have hIntertwines : E'.toAlgHom.comp ((D g).restrictScalars K) =
      (T.restrictScalars K).comp E'.toAlgHom :=
    AlgHom.ext he
  have hy := (cotangentOfAlgEquiv_eigen_iff E' ((D g).restrictScalars K)
    (T.restrictScalars K) hIntertwines _ x).mp (hx g)
  rw [hw] at hy
  change cotangentOfAlgHom (T.restrictScalars K) y = _ • y
  exact hy.trans (IsScalarTower.algebraMap_smul P _ y).symm

end

end Uniruledness.AbelianCover
