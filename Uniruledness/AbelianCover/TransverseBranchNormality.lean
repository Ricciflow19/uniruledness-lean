import Uniruledness.AbelianCover.BranchAlgebraNormalDescent
import Uniruledness.AbelianCover.BranchLocalCoordinates
import Uniruledness.AbelianCover.BranchPointLocalization
import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Normality on principal neighborhoods of transverse branch data
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential

noncomputable section

universe u

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.Smooth k A] {F : Type*} [Field F]

set_option maxHeartbeats 3000000 in
/-- Independent active branch differentials at a field-valued point give
a normal principal neighborhood in the affine character model. -/
theorem transverseBranch_exists_normal_away (f : A →+* F)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (x : Fin 3 → A) (hb : ∀ i, b i = D k A (x i))
    (s : Fin 4 → A) [IsDomain (BranchAlgebra s)] (hCover : Ideal.span (Set.range s) = ⊤)
    (hInd : LinearIndependent F
      (fun i : {i : Fin 4 // f (s i) = 0} => branchDifferentialAt f b (s i.val))) :
    ∃ z : A, f z ≠ 0 ∧ IsIntegrallyClosed (Localization.Away (algebraMap A (BranchAlgebra s) z)) := by
  obtain ⟨c, g, π, v, B, hg, hv, hZero, hUnit, hActive⟩ :=
    branchPoint_exists_unitDenominator f b s hCover hInd
  let S := Localization.Away c
  let _ : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway c
  let _ : Algebra.Smooth k S := Algebra.Smooth.comp k A S
  let s' := algebraMap A S ∘ s ∘ π
  let b' := branchDifferentialBasis (S := S) b
  let x' := algebraMap A S ∘ x
  have hb' (i : Fin 3) : b' i = D k S (x' i) := branchDifferentialBasis_apply b x hb i
  obtain ⟨r, d, _, hgd, hr, hu, he⟩ :=
    branchRatios_exist_etaleCoordinates k S g 1 (by simp) b' x' hb' s' v B hZero hUnit hActive
  let T := Localization.Away d
  let z₀ := (IsLocalization.Away.sec c d).1
  let z := c * z₀
  letI : IsLocalization.Away z T := IsLocalization.Away.mul_of_associated c z₀ d
    (IsLocalization.Away.associated_sec_fst c d)
  have hg_apply (a : A) : g (algebraMap A S a) = f a := DFunLike.congr_fun hg a
  have hc : f c ≠ 0 := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := S) c).map g
    rwa [hg_apply, isUnit_iff_ne_zero] at h
  have hz₀ : f z₀ ≠ 0 := by
    have h := congrArg g (IsLocalization.Away.sec_spec c d)
    rw [map_mul, hg_apply, hg_apply, map_pow] at h
    rw [← h]
    exact mul_ne_zero hgd (pow_ne_zero _ hc)
  have hzf : f z ≠ 0 := by
    rw [show z = c * z₀ from rfl, map_mul]
    exact mul_ne_zero hc hz₀
  have hz : z ≠ 0 := by
    intro h
    exact hzf (by rw [h, map_zero])
  have hInj : Function.Injective (algebraMap A T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hz)
  let σ := algebraMap A T ∘ s
  have hzC : algebraMap A (BranchAlgebra s) z ≠ 0 := by
    intro h
    have ht := congrArg (fun y : BranchAlgebra s => branchAlgebraCoordinates s y 0) h
    change (Finsupp.single 0 z : CoverCharacter →₀ A) 0 = 0 at ht
    exact hz (by simpa using ht)
  have hDomain : IsDomain (BranchAlgebra σ) := by
    letI := (branchAlgebraMap (algebraMap A T) s).toAlgebra
    letI := branchAlgebraMap_isLocalizationAway z hInj s
    exact IsLocalization.Away.isDomain (BranchAlgebra σ) hzC
  let vT := v.map (algebraMap S T).toMonoidHom
  let rT := algebraMap S T ∘ r
  have hσ (i : Fin 4) : σ (π i) = algebraMap S T (s' i) :=
    IsScalarTower.algebraMap_apply A S T _
  have hvT : σ (π 3) = (vT : T) := (hσ 3).trans (congrArg (algebraMap S T) hv)
  have hRatio : algebraMap S T ∘ s' = σ ∘ π := funext fun i => (hσ i).symm
  have hrT (i : Fin 3) (hi : i ∈ B) : rT i = branchLocalRatio (σ ∘ π) vT i := by
    rw [← hRatio]
    exact hr i hi
  have huT (i : Fin 3) (hi : i ∉ B) : IsUnit (branchLocalRatio (σ ∘ π) vT i) := by
    rw [← hRatio]
    exact hu i hi
  letI : Etale (cubeChartCoordinateMap k T rT) := he
  have h3 : IsUnit (3 : T) := by
    have h := (isUnit_iff_ne_zero.mpr (by norm_num : (3 : k) ≠ 0)).map (algebraMap k T)
    simpa only [map_ofNat] using h
  letI : IsIntegrallyClosed (BranchAlgebra σ) := branchMixedModel_normal k σ π vT hvT rT B hrT huT h3
  exact ⟨z, hzf, branchAlgebra_away_isIntegrallyClosed z hInj s⟩

end

end Uniruledness.AbelianCover
