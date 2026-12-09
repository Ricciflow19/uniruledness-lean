import Uniruledness.AbelianCover.EquationLogCotangentFrameComparison
import Uniruledness.AbelianCover.MixedChartCharacterRationalForms

/-!
# The logarithmic lattice of a mixed-chart character in the rational differential module
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable {K A F L : Type u} [Field K] [CharZero K] [CommRing A] [IsDomain A]
variable [Field F] [Field L] [CharZero L]
variable [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F] [Algebra A L] [Algebra F L]
variable [IsScalarTower K A F] [IsScalarTower K A L] [IsScalarTower A F L] [IsScalarTower K F L]
variable [IsFractionRing A F]

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
/-- In transverse coordinates, the rational images of the three
regular character generators span the pullback of the logarithmic
lattice multiplied by the character monomial. The logarithmic
coordinates are exactly the ramified directions with nonzero residue. -/
theorem mixedChartCharacterLogSpan_eq
    (a r : Fin 3 → A) (J : Finset (Fin 3)) (ha : ∀ i ∈ J, r i = a i)
    (hr : ∀ i ∈ J, r i ≠ 0) (c : Fin 3 → Fin 3)
    (b : Module.Basis (Fin 3) A Ω[A⁄K]) (hb : ∀ i, b i = D K A (r i))
    (φ : CubicRootAlgebra a →ₐ[K] L)
    (hφ : ∀ t : A, φ (algebraMap A (CubicRootAlgebra a) t) = algebraMap A L t) :
    let I := J.filter fun i => c i ≠ 0
    let q := fun i => if i ∈ I then r i else 1
    let y := φ (mixedChartCharacterMonomial a c)
    Submodule.span A (Set.range (fun i =>
      cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) a r J c i))) =
        (equationLogCotangent K A F q).map
          (y • (KaehlerDifferential.map K K F L).restrictScalars A) := by
  let I := J.filter fun i => c i ≠ 0
  let q (i : Fin 3) := if i ∈ I then r i else 1
  let y := φ (mixedChartCharacterMonomial a c)
  let p := (KaehlerDifferential.map K K F L).restrictScalars A
  let T : Ω[F⁄K] →ₗ[A] Ω[L⁄K] := y • p
  let B := fractionalLogCotangentFrame K A F b q
  let f (i : Fin 3) := cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) a r J c i)
  let k (i : Fin 3) : K := if i ∈ J then 3 else 1
  let t (i : Fin 3) : A := algebraMap K A ((k i)⁻¹)
  have ht (i : Fin 3) : IsUnit (t i) := by
    apply IsUnit.map (algebraMap K A)
    apply isUnit_iff_ne_zero.mpr
    apply inv_ne_zero
    by_cases hi : i ∈ J <;> simp [k, hi]
  have hn (i : Fin 3) (hi : i ∈ J) :
      φ (algebraMap A (CubicRootAlgebra a) (r i)) ≠ 0 := by
    rw [hφ, IsScalarTower.algebraMap_apply A F L]
    intro h
    apply hr i hi
    apply IsFractionRing.injective A F
    apply (algebraMap F L).injective
    simpa only [map_zero] using h
  have hGen (i : Fin 3) : f i = t i • T (B (Pi.basisFun A (Fin 3) i)) := by
    have hq : algebraMap A L (q i) =
        if i ∈ J ∧ c i ≠ 0 then algebraMap A L (r i) else 1 := by
      simp only [q, I, Finset.mem_filter]
      split <;> simp
    have hk : algebraMap A L (t i) = (if i ∈ J then (3 : L) else 1)⁻¹ := by
      rw [show t i = algebraMap K A ((k i)⁻¹) from rfl,
        ← IsScalarTower.algebraMap_apply K A L, map_inv₀]
      congr 1
      by_cases hi : i ∈ J <;> simp [k, hi, map_ofNat]
    have h := mixedChartCharacterDifferential_rational a r J ha c φ hn i
    dsimp only at h
    rw [hφ, ← hq, mul_inv_rev, ← hk] at h
    change cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) a r J c i) = _
    rw [h, show B (Pi.basisFun A (Fin 3) i) =
      (algebraMap A F (q i))⁻¹ • KaehlerDifferential.map K K A F (b i) from
        fractionalLogCotangentFrame_basis K A F b q i, hb, map_D]
    change y • (((algebraMap A L (q i))⁻¹ * algebraMap A L (t i)) •
      D K L (algebraMap A L (r i))) =
        t i • (y • KaehlerDifferential.map K K F L
          ((algebraMap A F (q i))⁻¹ • D K F (algebraMap A F (r i))))
    have hfq : (algebraMap A F (q i))⁻¹ • D K L (algebraMap A L (r i)) =
        (algebraMap A L (q i))⁻¹ • D K L (algebraMap A L (r i)) := by
      rw [← IsScalarTower.algebraMap_smul L ((algebraMap A F (q i))⁻¹), ← map_inv₀,
        ← IsScalarTower.algebraMap_apply A F L]
    rw [map_smul, map_D, ← IsScalarTower.algebraMap_apply A F L (r i), hfq,
      ← IsScalarTower.algebraMap_smul L (t i), smul_comm (algebraMap A L (t i)) y,
      smul_smul, mul_comm (algebraMap A L (t i)) (algebraMap A L (q i))⁻¹]
  change Submodule.span A (Set.range f) = (equationLogCotangent K A F q).map T
  have hI (i : Fin 3) (hi : i ∈ I) : r i ≠ 0 := hr i (Finset.mem_filter.mp hi).1
  rw [equationLogCotangent_eq_fractionalFrame K A F b r I hb hI]
  change Submodule.span A (Set.range f) = B.range.map T
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hGen]
    exact Submodule.smul_mem _ _ ⟨_, ⟨Pi.basisFun A (Fin 3) i, rfl⟩, rfl⟩
  · have hBasis : Submodule.span A (Set.range (Pi.basisFun A (Fin 3))) ≤
        (Submodule.span A (Set.range f)).comap (T.comp B) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change T (B (Pi.basisFun A (Fin 3) i)) ∈ Submodule.span A (Set.range f)
      obtain ⟨u, hu⟩ := ht i
      have hg : (↑u⁻¹ : A) • f i = T (B (Pi.basisFun A (Fin 3) i)) := by
        rw [hGen, ← hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      rw [← hg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    apply hBasis
    rw [(Pi.basisFun A (Fin 3)).span_eq]
    trivial

end

end Uniruledness.AbelianCover
