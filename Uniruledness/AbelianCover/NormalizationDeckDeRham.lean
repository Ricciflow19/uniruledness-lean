import Uniruledness.AbelianCover.HolomorphicAtlasPullbackComposition
import Uniruledness.AbelianCover.NormalizationDeckHolomorphicWalls
import Uniruledness.AbelianCover.NormalizationStokes

/-!
# Pullback and Kähler averaging by the analytic deck action
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup

/-- The deck group is finite, with each coordinate a cubic root of unity. -/
instance normalizationComplexDeckGroup_fintype : Fintype NormalizationComplexDeckGroup :=
  Fintype.ofFinite _

local instance normalizationDeckDeRham_charted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic deck action is holomorphic in every suitable pair of ordinary charts. -/
theorem normalizationDeck_holomorphicAtlasChartMap (g : G) :
    HolomorphicAtlasChartMap c (fun q : Z => g • q) where
  continuous := continuous_const_smul g
  analyticAt i j x hx hj := by
    let C := (normalizationComplexPoint_has_analyticChart i).choose
    let D := (normalizationComplexPoint_has_analyticChart j).choose
    exact C.transition_analyticAt_of_diagonal D (fun q => g • q) (continuous_const_smul g)
      (homogeneousMultiplier g) (normalizationComplexDeck_proj g) (fun _ => rfl) x hx hj

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A deck map has injective complex derivative in all suitable pairs of charts. -/
theorem normalizationDeck_chart_fderiv_injective (g : G) (i j : Z) (x : V)
    (hx : x ∈ (c i).target) (hj : g • ((c i).symm x) ∈ (c j).source) :
    Function.Injective (fderiv ℂ (c j ∘ (fun q : Z => g • q) ∘ (c i).symm) x) := by
  let φ (q : Z) := g • q
  let ψ (q : Z) := g⁻¹ • q
  let P := c j ∘ φ ∘ (c i).symm
  let Q := c i ∘ ψ ∘ (c j).symm
  have hQ : ψ ((c j).symm (P x)) ∈ (c i).source := by
    change g⁻¹ • ((c j).symm ((c j) (g • ((c i).symm x)))) ∈ (c i).source
    rw [(c j).left_inv hj, ← mul_smul, inv_mul_cancel, one_smul]
    exact (c i).map_target hx
  have hPAnalytic : AnalyticAt ℂ P x := (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j x hx hj
  have hQAnalytic : AnalyticAt ℂ Q (P x) :=
    (normalizationDeck_holomorphicAtlasChartMap g⁻¹).analyticAt j i (P x) ((c j).map_source hj) hQ
  have hp : ContinuousAt (φ ∘ (c i).symm) x :=
    (continuous_const_smul g).continuousAt.comp ((c i).symm.continuousAt hx)
  have hNear : Q ∘ P =ᶠ[𝓝 x] id := by
    filter_upwards [(c i).open_target.eventually_mem hx, hp.eventually ((c j).open_source.eventually_mem hj)] with y hy hJ
    change g • ((c i).symm y) ∈ (c j).source at hJ
    change (c i) (g⁻¹ • ((c j).symm ((c j) (g • ((c i).symm y))))) = y
    rw [(c j).left_inv hJ, ← mul_smul, inv_mul_cancel, one_smul, (c i).right_inv hy]
  have hChain : (fderiv ℂ Q (P x)).comp (fderiv ℂ P x) = ContinuousLinearMap.id ℂ V := by
    rw [← fderiv_comp x hQAnalytic.differentiableAt hPAnalytic.differentiableAt,
      hNear.fderiv_eq (𝕜 := ℂ), fderiv_id]
  change Function.Injective (fderiv ℂ P x)
  intro v w h
  have hv := DFunLike.congr_fun hChain v
  have hw := DFunLike.congr_fun hChain w
  change fderiv ℂ Q (P x) (fderiv ℂ P x v) = v at hv
  change fderiv ℂ Q (P x) (fderiv ℂ P x w) = w at hw
  exact hv.symm.trans ((congrArg (fderiv ℂ Q (P x)) h).trans hw)

/-- The real cohomology pullback of a normalization deck map. -/
def normalizationDeck_deRhamPullback (g : G) : AtlasDeRhamTwo c A →ₗ[ℝ] AtlasDeRhamTwo c A :=
  atlasDeRhamTwoPullback (s := id) (normalizationDeck_holomorphicAtlasChartMap g)
    normalizationComplexPoints_chartTransition_analyticAt (mem_chart_source V)

/-- A Kähler class remains Kähler after a deck pullback. -/
theorem normalizationDeck_deRhamPullback_mem_kahler (g : G) {a : AtlasDeRhamTwo c A}
    (ha : a ∈ kahlerChartClasses c A) :
    normalizationDeck_deRhamPullback g a ∈ kahlerChartClasses c A :=
  atlasDeRhamTwoPullback_mem_kahler (normalizationDeck_holomorphicAtlasChartMap g)
    normalizationComplexPoints_chartTransition_analyticAt (mem_chart_source V)
    (normalizationDeck_chart_fderiv_injective g) ha

/-- The real degree-two average over all normalization deck transformations. -/
def normalizationDeck_deRhamAverage (a : AtlasDeRhamTwo c A) : AtlasDeRhamTwo c A :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, normalizationDeck_deRhamPullback g a

/-- Averaging a Kähler class by the deck transformations gives a Kähler class. -/
theorem normalizationDeck_deRhamAverage_mem_kahler {a : AtlasDeRhamTwo c A} (ha : a ∈ kahlerChartClasses c A) :
    normalizationDeck_deRhamAverage a ∈ kahlerChartClasses c A :=
  kahlerChartClasses_finite_average (fun g : G => normalizationDeck_deRhamPullback g a)
    (fun g => normalizationDeck_deRhamPullback_mem_kahler g ha)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Deck pullbacks reverse composition of the deck maps. -/
theorem normalizationDeck_deRhamPullback_comp (g h : G) (a : AtlasDeRhamTwo c A) :
    normalizationDeck_deRhamPullback g (normalizationDeck_deRhamPullback h a) =
      normalizationDeck_deRhamPullback (h * g) a := by
  let hg := normalizationDeck_holomorphicAtlasChartMap g
  let hh := normalizationDeck_holomorphicAtlasChartMap h
  have hEq : (fun q : Z => h • q) ∘ (fun q : Z => g • q) =
      fun q : Z => (h * g) • q := funext fun q => (mul_smul h g q).symm
  let hs : ∀ p : Z, p ∈ (c (id p)).source := mem_chart_source V
  let T := normalizationComplexPoints_chartTransition_analyticAt
  exact (atlasDeRhamTwoPullback_comp hg hh hs T a).symm.trans
    (DFunLike.congr_fun (atlasDeRhamTwoPullback_congr (hg.comp hh hs)
      (normalizationDeck_holomorphicAtlasChartMap (h * g)) hs T hEq) a)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The deck average is invariant under every deck pullback. -/
theorem normalizationDeck_deRhamAverage_fixed (g : G) (a : AtlasDeRhamTwo c A) :
    normalizationDeck_deRhamPullback g (normalizationDeck_deRhamAverage a) =
      normalizationDeck_deRhamAverage a := by
  unfold normalizationDeck_deRhamAverage
  rw [(normalizationDeck_deRhamPullback g).map_smul, map_sum]
  congr 1
  simp_rw [normalizationDeck_deRhamPullback_comp]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h : G => normalizationDeck_deRhamPullback h a)

/-- Deck averaging is linear on the ordinary real degree-two de Rham space. -/
def normalizationDeck_deRhamAverageLinear : AtlasDeRhamTwo c A →ₗ[ℝ] AtlasDeRhamTwo c A :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, normalizationDeck_deRhamPullback g

@[simp] theorem normalizationDeck_deRhamAverageLinear_apply (a : AtlasDeRhamTwo c A) :
    normalizationDeck_deRhamAverageLinear a = normalizationDeck_deRhamAverage a := by
  simp only [normalizationDeck_deRhamAverageLinear, LinearMap.smul_apply, LinearMap.sum_apply,
    normalizationDeck_deRhamAverage]

/-- Averaging over the deck group leaves every fixed class unchanged. -/
theorem normalizationDeck_deRhamAverage_eq_self_of_fixed (a : AtlasDeRhamTwo c A)
    (ha : ∀ g : G, normalizationDeck_deRhamPullback g a = a) :
    normalizationDeck_deRhamAverage a = a := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalizationDeck_deRhamAverage]
  simp only [ha, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Applying a deck pullback before averaging only reindexes the average. -/
theorem normalizationDeck_deRhamAverage_pullback (g : G) (a : AtlasDeRhamTwo c A) :
    normalizationDeck_deRhamAverage (normalizationDeck_deRhamPullback g a) =
      normalizationDeck_deRhamAverage a := by
  unfold normalizationDeck_deRhamAverage
  congr 1
  simp_rw [normalizationDeck_deRhamPullback_comp]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => normalizationDeck_deRhamPullback h a)

end

end Uniruledness.AbelianCover
