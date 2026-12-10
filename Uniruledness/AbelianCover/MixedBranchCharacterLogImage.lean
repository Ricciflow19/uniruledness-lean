import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.BranchMixedChartMonomials
import Uniruledness.AbelianCover.CotangentAlgebraEquivalences
import Uniruledness.AbelianCover.MixedBranchLogCoordinates
import Uniruledness.AbelianCover.MixedChartCharacterLogSpan
import Uniruledness.AbelianCover.MixedChartCotangentBases
import Uniruledness.AbelianCover.MixedChartRegularCharacterImage

/-!
# The local logarithmic image in the original branch character frame
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable {K A F L : Type u} [Field K] [CharZero K] [CommRing A] [IsDomain A]
variable [Field F] [Field L] [CharZero L]
variable [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F] [Algebra A L] [Algebra F L]
variable [IsScalarTower K A F] [IsScalarTower K A L] [IsScalarTower A F L] [IsScalarTower K F L]
variable [IsFractionRing A F]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private theorem submodule_map_unit_smul {V W : Type*} [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (M : Submodule A V) (p : V →ₗ[A] W) (v : Aˣ) :
    M.map ((v : A) • p) = M.map p := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(v : A) • x, M.smul_mem _ hx, p.map_smul _ _⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(↑v⁻¹ : A) • x, M.smul_mem _ hx, ?_⟩
    change (v : A) • p ((↑v⁻¹ : A) • x) = p x
    rw [map_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

set_option maxHeartbeats 8400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a transverse mixed affine chart, the rational images of
regular forms of a prescribed mixed character are exactly the original
character section times the logarithmic lattice of its branch support. -/
theorem mixedBranchCharacterLogImage_iff (s : Fin 4 → A) (hs : ∀ j, s j ≠ 0)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i))
    [Etale (cubeChartCoordinateMap K A r)] {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (β : BranchAlgebra s →ₐ[K] L)
    (hβ : ∀ x : A, β (algebraMap A (BranchAlgebra s) x) = algebraMap A L x)
    (η : Ω[L⁄K]) :
    let b := branchLocalRatio (s ∘ π) v
    let e := (branchMixedModelEquiv s π v hv).restrictScalars K
    let φ := β.comp e.symm.toAlgHom
    let y := β (branchBasis s a 1)
    (∃ x : Ω[CubicRootAlgebra b⁄K],
      (∀ i, cotangentOfAlgHom ((cubicRootCoordinateScale b hξ i).restrictScalars K) x =
        algebraMap K (CubicRootAlgebra b) (ξ ^ (branchCharacterRelabel π a i).val) • x) ∧
        cotangentOfAlgHom φ x = η) ↔
      η ∈ (equationLogCotangent K A F (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => s j.val)).map
        (y • (KaehlerDifferential.map K K F L).restrictScalars A) := by
  let b := branchLocalRatio (s ∘ π) v
  let P := CubicRootAlgebra b
  let e := branchMixedModelEquiv s π v hv
  let φ := β.comp (e.restrictScalars K).symm.toAlgHom
  let c := branchCharacterRelabel π a
  let c' (i : Fin 3) : Fin 3 := ⟨(c i).val, ZMod.val_lt _⟩
  let y := β (branchBasis s a 1)
  let z := φ (mixedChartCharacterMonomial b c')
  let p := (KaehlerDifferential.map K K F L).restrictScalars A
  let M := equationLogCotangent K A F (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => s j.val)
  have hφ (x : A) : φ (algebraMap A P x) = algebraMap A L x := by
    change β (e.symm (algebraMap A P x)) = _
    rw [e.symm.commutes, hβ]
  have h₃ : IsUnit (3 : A) := by
    have h : IsUnit (algebraMap K A (3 : K)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map (algebraMap K A)
    simpa only [map_ofNat] using h
  have hNonzero (i : Fin 3) (hi : i ∈ J) : r i ≠ 0 := by
    rw [hr i hi]
    exact mul_ne_zero (v⁻¹).ne_zero (hs _)
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := mixedChartCotangent_coordinate_bases K A b r J hr hUnit h₃
  have he : η ∈ Submodule.span A
      (Set.range (fun i => cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) b r J c' i))) ↔
        η ∈ M.map (z • p) := by
    rw [mixedChartCharacterLogSpan_eq (F := F) b r J hr hNonzero c' b₀ hb₀ φ hφ]
    have hI : (J.filter fun i => c' i ≠ 0) = J.filter (fun i => c i ≠ 0) := by
      ext i
      simp only [Finset.mem_filter]
      have hz : c' i = 0 ↔ c i = 0 :=
        ⟨fun h => ZMod.val_injective 3 (congrArg Fin.val h), fun h => Fin.ext (congrArg ZMod.val h)⟩
      exact and_congr Iff.rfl (not_congr hz)
    simp only [hI]
    rw [mixedBranchCharacterLogCotangent_eq K A F s hs π v hv r J hr hUnit a]
  have hy : y = algebraMap A L ((v : A) ^ characterDegree a) * z := by
    have h := congrArg φ (branchMixedModelEquiv_basis s π v hv a (1 : A))
    change β (e.symm (e (branchBasis s a 1))) =
      φ (algebraMap A P 1 * ((algebraMap A P (v : A)) ^ characterDegree a *
        mixedChartCharacterMonomial b c')) at h
    rw [AlgEquiv.symm_apply_apply, map_one, one_mul, map_mul, ← map_pow, hφ] at h
    exact h
  have hM : M.map (y • p) = M.map (z • p) := by
    let u := v ^ characterDegree a
    have heq : y • p = (u : A) • (z • p) := by
      apply LinearMap.ext
      intro x
      change y • p x = (u : A) • (z • p x)
      rw [hy, mul_smul, IsScalarTower.algebraMap_smul L] <;> simp only [u, Units.val_pow_eq_pow_val]
    rw [heq, submodule_map_unit_smul M (z • p) u]
  change (∃ x : Ω[P⁄K],
      (∀ i, cotangentOfAlgHom ((cubicRootCoordinateScale b hξ i).restrictScalars K) x =
        algebraMap K P (ξ ^ (c i).val) • x) ∧ cotangentOfAlgHom φ x = η) ↔ η ∈ M.map (y • p)
  rw [hM]
  exact (mixedChartRegularCharacterImage_iff b r J hξ c b₁ hb₁ φ hφ η).trans he

end

end Uniruledness.AbelianCover
