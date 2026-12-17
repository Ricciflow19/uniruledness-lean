import Uniruledness.AbelianCover.ProductFiberDeRhamHomotopy
import Uniruledness.AbelianCover.ProductRightFiberNormalization
import Uniruledness.AbelianCover.ProductLocalPrimitiveOverlap

/-!
# Local primitives for classes whose two fiber restrictions vanish
-/

namespace Uniruledness.AbelianCover

open Set ContinuousAlternatingMap

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
  (t : N → J) (ht : ∀ p, p ∈ (d (t p)).source)

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x

local notation "P" => holomorphicProductCharts c d

include hs ht in
private theorem productChart_at (p : M × N) : p ∈ (P (s p.1, t p.2)).source :=
  ⟨hs p.1, ht p.2⟩

set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A product class with zero restrictions to both factor fibers has a
representative with normalized primitives over every convex right chart. -/
theorem exists_productNormalizedLocalPrimitives_of_zeroFiberRestrictions [PreconnectedSpace N]
    (o : M) (q₀ : N) (a : AtlasDeRhamTwo P (A P))
    (center : J → N) (hCenter : ∀ j, center j ∈ (d j).source)
    (hConv : ∀ j, Convex ℝ (d j).target)
    (hLeft : (holomorphicProductCharts_leftFiber c d hc q₀).deRhamTwoPullback hc
      (holomorphicProductCharts_transition_analyticAt c d hc hd) (productChart_at s hs t ht) a = 0)
    (hRight : (holomorphicProductCharts_rightFiber c d hd o).deRhamTwoPullback hd
      (holomorphicProductCharts_transition_analyticAt c d hc hd) (productChart_at s hs t ht) a = 0) :
    ∃ η : closedChartTwoForms P (A P), Submodule.Quotient.mk η = a ∧
      ∀ j, Nonempty (NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o)) := by
  let hp := productChart_at s hs t ht
  let hTrans := holomorphicProductCharts_transition_analyticAt c d hc hd
  obtain ⟨η, hη, hZero⟩ := exists_closedProductTwoFormRepresentative_zero_onRightFiber hc hd hp ht o a hRight
  refine ⟨η, hη, fun j => ?_⟩
  let q := center j
  let f := holomorphicProductCharts_leftFiber c d hc q
  let ζ := f.closedChartTwoFormsPullback hc hTrans hp η
  have hζ : (Submodule.Quotient.mk ζ : AtlasDeRhamTwo c (A c)) = 0 := by
    change f.deRhamTwoPullback hc hTrans hp (Submodule.Quotient.mk η) = 0
    rw [hη]
    exact (productLeftFiber_deRhamTwoPullback_eq hc hd hp t ht q q₀ a).trans hLeft
  have hζ' : (Submodule.Quotient.mk ζ : AtlasDeRhamTwo c (A c)) = Submodule.Quotient.mk 0 := hζ
  obtain ⟨ξ, hξ⟩ := (atlasDeRhamTwo_classes_eq_iff c (A c) ζ 0).mp hζ'
  have hSlice (i : I) (x : E) (hx : x ∈ (c i).target) :
      (η.val (i, j) (x, d j q)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E F) =
        extDeriv (ξ.val i) x := by
    have h := hξ i x hx
    change ζ.val i x - 0 = _ at h
    rw [sub_zero] at h
    have hVal := productLeftFiber_chartFormPullback_at hc hd hp q j (hCenter j)
      ⟨η.val, η.property.1⟩ i x hx
    change ζ.val i x = _ at hVal
    exact hVal.symm.trans h
  obtain ⟨θ, hθ, hCompat, hD, hFiber⟩ := exists_productLocalTwoFormPrimitive hc hd η j
    (subset_rfl : (d j).target ⊆ (d j).target) (d j).open_target (hConv j) ((d j).map_source (hCenter j))
    ξ hSlice (s o) (c (s o) o) ((c (s o)).map_source (hs o)) (hZero _ (hs o) j)
  exact ⟨⟨θ, hθ, hCompat, hD, hFiber⟩⟩

end

end Uniruledness.AbelianCover
