import Uniruledness.AbelianCover.BranchAlgebraCharacterAction
import Uniruledness.AbelianCover.BranchMixedCotangentWeightCoordinates
import Uniruledness.AbelianCover.MixedBranchCharacterLogImage
import Uniruledness.AbelianCover.RationalCotangentDeckBasis

/-!
# The mixed chart's regular rational weight lattice is logarithmic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable {K A F L : Type u} [Field K] [CharZero K] [CommRing A] [IsDomain A]
variable [Field F] [Field L] [CharZero L] [Algebra K A] [Algebra K F] [Algebra K L]
variable [Algebra A F] [Algebra A L] [Algebra F L] [IsScalarTower K A F] [IsScalarTower K A L]
variable [IsScalarTower A F L] [IsScalarTower K F L] [IsFractionRing A F]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 9400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Intersection of regular rational forms with a deck weight on a mixed
chart is the branch eigenfunction times the corresponding logarithmic
lattice. The regular embedding and all field operators use one field. -/
theorem mixedBranchRationalWeightLattice_iff (s : Fin 4 → A) (hs : ∀ j, s j ≠ 0)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i))
    [Etale (cubeChartCoordinateMap K A r)] {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (β : BranchAlgebra s →ₐ[K] L)
    (hβ : ∀ x : A, β (algebraMap A (BranchAlgebra s) x) = algebraMap A L x)
    (hInj : Function.Injective (cotangentOfAlgHom β)) (σ : CoverCharacter → L ≃ₐ[F] L)
    (hComm : ∀ g, β.comp ((branchAlgebraCharacterAction s hξ g).restrictScalars K) =
      ((σ g).restrictScalars K).toAlgHom.comp β)
    (hY : ∀ g, σ g (β (branchBasis s a 1)) =
      algebraMap K L (ξ ^ (∑ j : Fin 3, a j * g j).val) * β (branchBasis s a 1))
    (η : Ω[L⁄K]) :
    let y := β (branchBasis s a 1)
    ((∃ x : Ω[BranchAlgebra s⁄K], cotangentOfAlgHom β x = η) ∧
      ∀ g, cotangentOfAlgHom ((σ g).restrictScalars K).toAlgHom η =
        ξ ^ (∑ j : Fin 3, a j * g j).val • η) ↔
      η ∈ (equationLogCotangent K A F (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => s j.val)).map
        (y • (KaehlerDifferential.map K K F L).restrictScalars A) := by
  let b := branchLocalRatio (s ∘ π) v
  let E := (branchMixedModelEquiv s π v hv).restrictScalars K
  let φ := β.comp E.symm.toAlgHom
  let D (g : CoverCharacter) := branchAlgebraCharacterAction s hξ g
  let w (g : CoverCharacter) := ξ ^ (∑ j : Fin 3, a j * g j).val
  let y := β (branchBasis s a 1)
  let M := equationLogCotangent K A F (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => s j.val)
  let p := (KaehlerDifferential.map K K F L).restrictScalars A
  have eφ : φ.comp E.toAlgHom = β := AlgHom.ext (fun x => congrArg β (E.symm_apply_apply x))
  have he (x : Ω[BranchAlgebra s⁄K]) :
      cotangentOfAlgHom φ (cotangentOfAlgEquiv E x) = cotangentOfAlgHom β x := by
    change cotangentOfAlgHom φ (cotangentOfAlgHom E.toAlgHom x) = _
    rw [← LinearMap.comp_apply, ← cotangentOfAlgHom_comp, eφ]
  have hDeck (g : CoverCharacter) (x : Ω[BranchAlgebra s⁄K]) :
      cotangentOfAlgHom β (cotangentOfAlgHom ((D g).restrictScalars K) x) =
        cotangentOfAlgHom ((σ g).restrictScalars K).toAlgHom (cotangentOfAlgHom β x) := by
    have h := congrArg cotangentOfAlgHom (hComm g)
    simp only [cotangentOfAlgHom_comp] at h
    exact DFunLike.congr_fun h x
  have hMixed := mixedBranchCharacterLogImage_iff (F := F) s hs π v hv r J hr hUnit hξ a β hβ η
  constructor
  · rintro ⟨⟨x, hx⟩, hw⟩
    have hX (g : CoverCharacter) :
        cotangentOfAlgHom ((D g).restrictScalars K) x = w g • x := by
      apply hInj
      rw [hDeck, map_smul, hx]
      exact hw g
    have hy := branchMixedCotangent_weightCoordinates s π v hv hξ D
      (branchAlgebraCharacterAction_basis s hξ) a x hX
    exact hMixed.mp ⟨cotangentOfAlgEquiv E x, hy, (he x).trans hx⟩
  · intro h
    obtain ⟨u, _, hu⟩ := hMixed.mpr h
    refine ⟨⟨(cotangentOfAlgEquiv E).symm u, ?_⟩, ?_⟩
    · rw [← he, LinearEquiv.apply_symm_apply]
      exact hu
    · change η ∈ M.map (y • p) at h
      obtain ⟨ω, _, rfl⟩ := h
      intro g
      change cotangentOfAlgHom ((σ g).restrictScalars K).toAlgHom
          (y • KaehlerDifferential.map K K F L ω) =
        w g • (y • KaehlerDifferential.map K K F L ω)
      rw [cotangentOfAlgHom_smul, rationalCotangentDeck_fixes_base]
      change (σ g) y • KaehlerDifferential.map K K F L ω =
        w g • (y • KaehlerDifferential.map K K F L ω)
      rw [show σ g y = algebraMap K L (w g) * y from hY g,
        mul_smul, IsScalarTower.algebraMap_smul L]

end

end Uniruledness.AbelianCover
