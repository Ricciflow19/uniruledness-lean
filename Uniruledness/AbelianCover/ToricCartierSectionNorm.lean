import Mathlib.RingTheory.Norm.Transitivity
import Uniruledness.AbelianCover.CanonicalCubeRationalFrames
import Uniruledness.AbelianCover.ToricFunctionFieldCartierFrames
import Uniruledness.AbelianCover.ToricNormalization
import Uniruledness.AppendixA.EffectiveDivisors

/-!
# A global toric Cartier section from norms of regular coefficients
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance toricSectionNormIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev A (i : MaximalChart) := ChartRing K (chartFacets i)

private theorem divisorTransition_nsmul_norm (n : ℕ) (D : InvariantDivisor)
    {s : Finset (Fin 6)} {i j : MaximalChart} (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    divisorTransition K (n • D) hi hj = divisorTransition K D hi hj ^ n := by
  induction n with
  | zero =>
    have h : principalCharacterCoefficients (0 : Character) = 0 := by
      funext a
      simp [principalCharacterCoefficients]
    rw [zero_nsmul, ← h, divisorTransition_principal, pow_zero]
  | succ n ih => rw [succ_nsmul, divisorTransition_add, ih, pow_succ]

variable (L : Type u) [Field L] [Algebra (F K) L] [FiniteDimensional (F K) L]

private abbrev coefficient (D : InvariantDivisor) (z : L) (i : MaximalChart) : L :=
  z / algebraMap (F K) L (toricFunctionFieldCartierFrame K D i : F K)

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineIntegralCoefficient_norm (D : InvariantDivisor) (z : L) (i : MaximalChart)
    (h : letI : Algebra (A K i) L := ((algebraMap (F K) L).comp (branchLogFaceFieldMap K (maximalFace i))).toAlgebra
      IsIntegral (A K i) (coefficient K L D z i)) :
    ∃ x : A K i, branchLogFaceFieldMap K (maximalFace i) x =
      Algebra.norm (F K) (coefficient K L D z i) := by
  letI : Algebra (A K i) (F K) := branchLogFaceAlgebra K (maximalFace i)
  letI : Algebra (A K i) L := ((algebraMap (F K) L).comp (branchLogFaceFieldMap K (maximalFace i))).toAlgebra
  letI : IsScalarTower (A K i) (F K) L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsDomain (A K i) := chartRing_isDomain K _
  letI : UniqueFactorizationMonoid (A K i) := maximalChartRing_uniqueFactorization K i
  letI : IsFractionRing (A K i) (F K) := branchLogFaceIsFractionRing K (maximalFace i)
  exact (isIntegrallyClosed_iff (F K)).mp inferInstance (Algebra.isIntegral_norm (R := A K i) (F K) (L := L) h)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Norms of nonzero rational section coefficients that are integral
on each maximal chart give a nonzero global toric Cartier section of
the degree multiple of the divisor. -/
theorem toricCartierSection_exists_norm (D : InvariantDivisor) (z : L) (hz : z ≠ 0)
    (h : ∀ i : MaximalChart,
      letI : Algebra (A K i) L := ((algebraMap (F K) L).comp (branchLogFaceFieldMap K (maximalFace i))).toAlgebra
      IsIntegral (A K i) (coefficient K L D z i)) :
    ∃ σ : ToricSection K (Module.finrank (F K) L • D), σ.toTorus ≠ 0 := by
  let n := Module.finrank (F K) L
  let q := algebraMap (F K) L
  choose x hx using fun i => affineIntegralCoefficient_norm K L D z i (h i)
  have hNonzero (i : MaximalChart) : x i ≠ 0 := by
    have hzi : coefficient K L D z i ≠ 0 := div_ne_zero hz
      ((toricFunctionFieldCartierFrame K D i).isUnit.map q).ne_zero
    intro hi
    have he := hx i
    rw [hi, map_zero] at he
    exact (Algebra.norm_ne_zero_iff (R := F K)).mpr hzi he.symm
  let σ : ToricSection K (n • D) :=
    { onChart := x
      compatible := by
        intro i j
        let s := overlapFace i j
        let hi : s.val ⊆ chartFacets i := Finset.inter_subset_left
        let hj : s.val ⊆ chartFacets j := Finset.inter_subset_right
        let u := divisorTransition K D hi hj
        let v (k : MaximalChart) : F K := toricFunctionFieldCartierFrame K D k
        have hFrame : v i * branchLogFaceFieldMap K s u = v j :=
          congrArg Units.val (toricFunctionFieldCartierFrame_transition K D s i j hi hj)
        have hRel : coefficient K L D z i = q (branchLogFaceFieldMap K s u) * coefficient K L D z j := by
          change z / q (v i) = q (branchLogFaceFieldMap K s u) * (z / q (v j))
          rw [← mul_div_assoc]
          apply (eq_div_iff ((toricFunctionFieldCartierFrame K D j).isUnit.map q).ne_zero).mpr
          change z / q (v i) * q (v j) = q (branchLogFaceFieldMap K s u) * z
          rw [← hFrame, map_mul, ← mul_assoc,
            div_mul_cancel₀ _ ((toricFunctionFieldCartierFrame K D i).isUnit.map q).ne_zero, mul_comm]
        have hRestrict (k : MaximalChart) (hk : s.val ⊆ chartFacets k) :
            branchLogFaceFieldMap K s (restrictChartRing K hk (x k)) =
              Algebra.norm (F K) (coefficient K L D z k) :=
          (RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K s (maximalFace k) hk) (x k)).trans (hx k)
        letI : Algebra (ChartRing K s.val) (F K) := branchLogFaceAlgebra K s
        letI : IsFractionRing (ChartRing K s.val) (F K) := branchLogFaceIsFractionRing K s
        apply IsFractionRing.injective (ChartRing K s.val) (F K)
        change branchLogFaceFieldMap K s
          ((divisorTransition K (n • D) hi hj : ChartRing K s.val) * restrictChartRing K hj (x j)) =
            branchLogFaceFieldMap K s (restrictChartRing K hi (x i))
        rw [divisorTransition_nsmul_norm, map_mul, Units.val_pow_eq_pow_val, map_pow, hRestrict j hj, hRestrict i hi,
          hRel, map_mul, Algebra.norm_algebraMap] }
  refine ⟨σ, fun hz' => hNonzero 0 ?_⟩
  apply sectionOnTorus_injective K (n • D) 0 (chartFacets 0)
  change σ.toTorus = sectionOnTorus K (n • D) 0 (chartFacets 0) 0
  rw [hz', map_zero]

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular rational coefficient family of a positive power of
the pulled-back cubed canonical Cartier divisor must vanish. -/
theorem toricCanonicalPowers_regularRationalCoefficient_eq_zero [CharZero (F K)]
    (m : ℕ) (hm : 0 < m) (z : L)
    (h : ∀ i : MaximalChart,
      letI : Algebra (A K i) L := ((algebraMap (F K) L).comp (branchLogFaceFieldMap K (maximalFace i))).toAlgebra
      IsIntegral (A K i) (coefficient K L (m • canonicalCubeBaseDivisor) z i)) : z = 0 := by
  by_contra hz
  obtain ⟨σ, hσ⟩ := toricCartierSection_exists_norm K L (m • canonicalCubeBaseDivisor) z hz h
  have hy := ((ToricSection.exists_nonzero_iff_effectiveCoordinates K _).mp ⟨σ, hσ⟩).2.1
  rw [smul_smul] at hy
  let n := Module.finrank (F K) L * m
  change 0 ≤ (effectiveCoordinates (classCoordinates (n • canonicalCubeBaseDivisor))).y at hy
  have hn : 0 < n := Nat.mul_pos Module.finrank_pos hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hY : (effectiveCoordinates (classCoordinates (n • canonicalCubeBaseDivisor))).y = -(n : ℤ) := by
    rw [effectiveCoordinates_classCoordinates]
    change (n • canonicalCubeBaseDivisor) 1 + (n • canonicalCubeBaseDivisor) 2 +
      (n • canonicalCubeBaseDivisor) 5 = _
    simp [canonicalCubeBaseDivisor, boundaryDivisor, Pi.smul_apply, nsmul_eq_mul] <;> ring
  rw [hY] at hy
  omega

end

end Uniruledness.AbelianCover
