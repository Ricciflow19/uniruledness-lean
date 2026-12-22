import Uniruledness.AbelianCover.CubicRootFiberPoints
import Uniruledness.AbelianCover.NormalizationBoundaryIntersectionLength
import Uniruledness.AbelianCover.NormalizationFixedIntersectionBranchValues

/-!
# Rational points at the ramified fixed triple boundary intersection
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable {K : Type u} [Field K] [IsAlgClosed K]

variable (K) [CharZero K]

local instance fixedIntersectionPointsBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev s := (maximalChartOriginEvaluation K 0).toRingHom ∘ hBranchChartSections K 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At this fixed intersection one cubic coordinate vanishes and
the other two each admit three choices. -/
theorem hBranchFixedIntersectionFiber_card_points {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Nat.card (BranchAlgebra (s K) →ₐ[K] K) = 9 := by
  have hs₀ : s K 0 = 0 := (hBranchChartOriginValue K 0).trans (by norm_num [hBranchCoefficient])
  have hs₁ : s K 1 = 1 := (hBranchChartOriginValue K 1).trans (by norm_num [hBranchCoefficient])
  have hs₂ : s K 2 = 1 := (hBranchChartOriginValue K 2).trans (by norm_num [hBranchCoefficient])
  have hs₃ : s K 3 = 2 := (hBranchChartOriginValue K 3).trans (by norm_num [hBranchCoefficient])
  have hnonzero : ∀ i : Fin 3, s K i.succ ≠ 0 := by
    intro i
    fin_cases i
    · change s K 1 ≠ 0
      rw [hs₁]
      exact one_ne_zero
    · change s K 2 ≠ 0
      rw [hs₂]
      exact one_ne_zero
    · change s K 3 ≠ 0
      rw [hs₃]
      norm_num
  let E : Fin 3 ≃ {i : Fin 4 // s K i ≠ 0} := by
    refine Equiv.ofBijective (fun i => ⟨i.succ, hnonzero i⟩) ⟨?_, ?_⟩
    · intro i j h
      exact Fin.succ_injective 3 (congrArg Subtype.val h)
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases (fun hi => (hi hs₀).elim) (fun j _ => ⟨j, Subtype.ext rfl⟩) i
  rw [branchAlgebra_card_rationalPoints (s K) hξ ⟨1, by rw [hs₁]; exact one_ne_zero⟩,
    ← Nat.card_congr E, Nat.card_fin]
  decide

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual nonreduced fixed-boundary pullback has nine rational
points over the algebraically closed coefficient field. -/
theorem hBranchNormalization_fixedBoundaryIntersection_card_points {ξ : K}
    (hξ : IsPrimitiveRoot ξ 3) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let b := boundaryIntersectionInclusion K (chartFacets 0)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let f := pullback.fst b p ≫ b ≫ toricStructureMap K
    Nat.card {x : Spec (CommRingCat.of K) ⟶ pullback b p // x ≫ f = 𝟙 _} = 9 := by
  let b := boundaryIntersectionInclusion K (chartFacets 0)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let f := pullback.fst b p ≫ b ≫ toricStructureMap K
  obtain ⟨E, hE, _⟩ := hBranchNormalization_maximalBoundaryIntersection_length K 0 hζ
  let R := BranchAlgebra (s K)
  let g := Spec.map (CommRingCat.ofHom (algebraMap K R))
  have hg : E.inv ≫ f = g := hE
  let J : {x : Spec (CommRingCat.of K) ⟶ pullback b p // x ≫ f = 𝟙 _} ≃
      {x : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) // x ≫ g = 𝟙 _} :=
    { toFun := fun x => ⟨x.val ≫ E.hom, by rw [Category.assoc, ← hg, E.hom_inv_id_assoc, x.property]⟩
      invFun := fun x => ⟨x.val ≫ E.inv, by rw [Category.assoc, hg, x.property]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  exact (Nat.card_congr (J.trans (affineRationalPointEquiv K R))).trans
    (hBranchFixedIntersectionFiber_card_points K hξ)

set_option backward.isDefEq.respectTransparency false in
/-- The nonreduced fixed-boundary pullback has nine closed points. -/
theorem hBranchNormalization_fixedBoundaryIntersection_card_closedPoints {ξ : K}
    (hξ : IsPrimitiveRoot ξ 3) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card (closedPoints (↥(pullback (boundaryIntersectionInclusion K (chartFacets 0))
      (toricKummerCoverMap K (hBranchRatio K)) : Scheme.{u}))) = 9 := by
  let b := boundaryIntersectionInclusion K (chartFacets 0)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let f := pullback.fst b p ≫ b ≫ toricStructureMap K
  obtain ⟨e, he⟩ := maximalBoundaryIntersection_spec K 0
  letI : IsFinite p := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsFinite f := by
    change IsFinite (pullback.fst b p ≫ b ≫ toricStructureMap K)
    rw [show b ≫ toricStructureMap K = e.hom from he]
    infer_instance
  exact (Nat.card_congr (pointEquivClosedPoint f).symm).trans
    (hBranchNormalization_fixedBoundaryIntersection_card_points K hξ hζ)

end

end Uniruledness.AbelianCover
