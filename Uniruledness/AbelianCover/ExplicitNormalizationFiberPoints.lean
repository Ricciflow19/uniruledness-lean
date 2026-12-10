import Uniruledness.AbelianCover.CubicRootFiberPoints
import Uniruledness.AbelianCover.ExplicitNormalizationAffineFibers
import Uniruledness.AbelianCover.ExplicitBranchScrollCharts

/-!
# Closed points of the explicit normalization fibers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance affineFiberPointsBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]
variable {F : Type u} [Field F] [IsAlgClosed F]

private theorem some_branchValue_ne_zero (i : MaximalChart)
    (q : ChartRing K (chartFacets i) →+* F) :
    ∃ j, q (hBranchChartSections K i j) ≠ 0 := by
  by_contra! h
  have hSpan : Ideal.span (Set.range (hBranchChartSections K i)) ≤ RingHom.ker q :=
    Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact h j)
  have hUnit : Ideal.span (Set.range (hBranchChartSections K i)) = ⊤ :=
    hBranchSection_span_eq_top K i
  rw [hUnit] at hSpan
  have hOne : q 1 = 0 := hSpan (show (1 : ChartRing K (chartFacets i)) ∈ ⊤ from trivial)
  exact one_ne_zero ((map_one q).symm.trans hOne)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over each maximal chart, an algebraically closed field fiber has
three to the number of nonzero specialized branch sections minus one
closed points. The same fiber has total algebra length 27. -/
theorem hBranchNormalization_affineFiber_card_closedPoints (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    {ξ : F} (hξ : IsPrimitiveRoot ξ 3) (q : ChartRing K (chartFacets i) →+* F) :
    let p := toricKummerCoverMap K (hBranchRatio K)
    let v := Spec.map (CommRingCat.ofHom q) ≫ maximalChartInclusion K i
    Nat.card (closedPoints (↥(pullback v p : Scheme.{u}))) =
      3 ^ (Nat.card {j : Fin 4 // q (hBranchChartSections K i j) ≠ 0} - 1) := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  let v := Spec.map (CommRingCat.ofHom q) ≫ maximalChartInclusion K i
  let f := pullback.fst v p
  let R := BranchAlgebra (q ∘ hBranchChartSections K i)
  let g := Spec.map (CommRingCat.ofHom (algebraMap F R))
  let S := Spec (CommRingCat.of F)
  obtain ⟨e, he, _⟩ := hBranchNormalization_affineFiber K i hζ q
  letI : IsFinite p := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsFinite f := inferInstanceAs (IsFinite (pullback.fst v p))
  have hg : e.inv ≫ f = g := he
  let E : {x : S ⟶ pullback v p // x ≫ f = 𝟙 S} ≃
      {x : S ⟶ Spec (CommRingCat.of R) // x ≫ g = 𝟙 S} :=
    { toFun := fun x => ⟨x.val ≫ e.hom, by rw [Category.assoc, ← hg, e.hom_inv_id_assoc, x.property]⟩
      invFun := fun x => ⟨x.val ≫ e.inv, by rw [Category.assoc, hg, x.property]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  let H := (pointEquivClosedPoint f).symm.trans (E.trans (affineRationalPointEquiv F R))
  exact (Nat.card_congr H).trans
    (branchAlgebra_card_rationalPoints _ hξ (some_branchValue_ne_zero K i q))

end

end Uniruledness.AbelianCover
