import Uniruledness.AbelianCover.AffineCoverCotangentDerivedPullback
import Uniruledness.AbelianCover.CotangentCechComparisonNaturality
import Uniruledness.AbelianCover.CotangentCechFamilyProjection
import Uniruledness.AbelianCover.NormalizationCotangentDerivedCharacterDecomposition

/-!
# Base cotangent pullback is injective on first algebraic cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance invariantDerivedPullbackIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance invariantDerivedPullbackHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev f := toricStructureMap K
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev U := toricCechChartOpen K
private abbrev V (i : MaximalChart) := p K ⁻¹ᵁ U K i
private abbrev P := schemeCotangentPresheaf K (f K)
private abbrev Q := normalizationCotangentPresheafOnBase K

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationPreimageCotangentCechHOneEquiv_linearMap :
    (normalizationPreimageCotangentCechHOneEquiv K).toLinearMap =
      modulePresheafCechHOneMap
        (cechPreimageComparison (p K) (schemeCotangentPresheaf K (p K ≫ f K)) (U K)) := by
  apply LinearMap.ext
  intro c
  let b := cechOneBoundaries (modulePresheafCechDifferentialZero (Q K) (U K))
    (modulePresheafCechDifferentialOne (Q K) (U K)) (modulePresheafCech_square (Q K) (U K))
  obtain ⟨x, rfl⟩ := b.range.mkQ_surjective c
  rfl

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Geometric base pullback is the trivial-character inclusion,
after identifying its source and target with the affine Čech groups. -/
theorem normalizationCotangentCechHOnePullback_factor {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    schemeCotangentCechHOnePullback (K := K) (p := p K) (U := U K) (f := f K) =
      (normalizationPreimageCotangentCechHOneEquiv K).toLinearMap.comp
        ((modulePresheafCechHOneMap (modulePresheafCechMap
          (normalizationCotangentCharacterInclusion K hξ 0) (U K))).comp
          (normalizationInvariantCotangentCechPullbackEquiv K hξ).toLinearMap) := by
  let γ := normalizationInvariantCotangentPullback K hξ
  let j := normalizationCotangentCharacterInclusion K hξ 0
  let E := normalizationInvariantCotangentCechPullbackEquiv K hξ
  have hγ (T : Finset MaximalChart) (hT : T.Nonempty) :
      Function.Bijective (γ.app (op (T.inf (U K)))) := by
    obtain ⟨i, hi⟩ := hT
    rw [← cechFaceOpen_eq K T ⟨i, hi⟩]
    exact normalizationInvariantCotangentPullback_face_bijective K hξ i _
      (fun _ hr => mem_cechCommonRays.mp hr i hi)
  have hE : E.toLinearMap = modulePresheafCechHOneMap (modulePresheafCechMap γ (U K)) := by
    apply LinearMap.ext
    intro c
    let b := cechOneBoundaries (modulePresheafCechDifferentialZero (P K) (U K))
      (modulePresheafCechDifferentialOne (P K) (U K)) (modulePresheafCech_square (P K) (U K))
    obtain ⟨x, rfl⟩ := b.range.mkQ_surjective c
    change modulePresheafCechHOneEquivOfSectionwiseBijective γ (U K) hγ (Submodule.Quotient.mk x) =
      modulePresheafCechHOneMap (modulePresheafCechMap γ (U K)) (Submodule.Quotient.mk x)
    rw [modulePresheafCechHOneEquivOfSectionwiseBijective_apply_mk, modulePresheafCechHOneMap_apply_mk]
  have hFactor : schemeCotangentPresheafPullback K (f K) (p K) = γ ≫ j := by
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  unfold schemeCotangentCechHOnePullback schemeCotangentPresheafCechPullback
  rw [hFactor, modulePresheafCechHOneMap_comp, modulePresheafCechHOneMap_natTrans_comp, hE,
    normalizationPreimageCotangentCechHOneEquiv_linearMap K] <;> rfl

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual ordinary cotangent pullback to the normalization's
preimage complex is injective on first cohomology. -/
theorem normalizationCotangentCechHOnePullback_injective {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Function.Injective (schemeCotangentCechHOnePullback (K := K) (p := p K) (U := U K) (f := f K)) := by
  let Q₀ := normalizationCotangentCharacterPresheaf K hξ 0
  let j := normalizationCotangentCharacterInclusion K hξ 0
  let r := modulePresheafFamilyProjection (Q K) (normalizationCotangentCharacterPresheaf K hξ)
    (normalizationCotangentCharacterInclusion K hξ)
    (normalizationCotangentCharacterAssembly_bijective K hξ) 0
  let E := normalizationInvariantCotangentCechPullbackEquiv K hξ
  let C := normalizationPreimageCotangentCechHOneEquiv K
  have hLeft : j ≫ r = 𝟙 Q₀ :=
    modulePresheafFamilyProjection_comp_inclusion (Q K) (normalizationCotangentCharacterPresheaf K hξ)
      (normalizationCotangentCharacterInclusion K hξ)
      (normalizationCotangentCharacterAssembly_bijective K hξ) 0
  let J := modulePresheafCechHOneMap (modulePresheafCechMap j (U K))
  let R := modulePresheafCechHOneMap (modulePresheafCechMap r (U K))
  have hRetr : R.comp J = LinearMap.id :=
    (modulePresheafCechHOneMap_natTrans_comp (U := U K) j r).symm.trans
      ((congrArg (fun m => modulePresheafCechHOneMap (modulePresheafCechMap m (U K))) hLeft).trans
        modulePresheafCechHOneMap_natTrans_id)
  have hJ : Function.Injective J :=
    (show Function.LeftInverse R J from fun x => DFunLike.congr_fun hRetr x).injective
  rw [normalizationCotangentCechHOnePullback_factor K hξ]
  exact C.injective.comp (hJ.comp E.injective)

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback from the base's actual first derived cotangent cohomology
into the normalization's first derived cotangent cohomology is injective. -/
theorem normalizationCotangentDerivedHOnePullback_injective {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (p K ≫ f K)
    Function.Injective (affineCoverCotangentDerivedHOnePullback K (f K) (p K) (U K)
      (toricCechIntersection_isAffine K) (toricCechChartOpen_iSup K)) := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (p K ≫ f K)
  exact (normalizationCotangentDerivedHOneEquiv K).injective.comp
    ((normalizationCotangentCechHOnePullback_injective K hξ).comp
      (toricBaseCotangentDerivedHOneEquiv K).symm.injective)

end

end Uniruledness.AbelianCover
