import Uniruledness.AbelianCover.ProductHolomorphicAtlas
import Uniruledness.AbelianCover.CoordinateClosedProductOneForms

/-!
# Representatives vanishing on a distinguished right fiber
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set
open scoped Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  {s : M × N → I × J} (hs : ∀ p, p ∈ (holomorphicProductCharts c d (s p)).source)
  {t : N → J} (ht : ∀ p, p ∈ (d (t p)).source)

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x

local notation "P" => holomorphicProductCharts c d
local notation "L" => ContinuousLinearMap.inr ℝ E F
local notation "S" => ContinuousLinearMap.snd ℝ E F

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [CompleteSpace F] in
include hc hd hs in
/-- Restricting to a right fiber evaluates the form on vertical vectors. -/
theorem productRightFiber_chartFormPullback_at {n : ℕ}
    (p : M) (i : I) (hp : p ∈ (c i).source)
    (η : smoothCompatibleChartForms P (A P) n) (j : J) (y : F) (hy : y ∈ (d j).target) :
    HolomorphicAtlasMap.chartFormPullback d P (fun q => (p, q)) s η.val j y =
      (η.val (i, j) (c i p, y)).compContinuousLinearMap L := by
  let T := P (i, j) ∘ (fun q : N => (p, q)) ∘ (d j).symm
  have hP : (p, (d j).symm y) ∈ (P (i, j)).source := ⟨hp, (d j).map_target hy⟩
  have h := (holomorphicProductCharts_rightFiber c d hd p).chartFormPullback_eventuallyEq
    (holomorphicProductCharts_transition_analyticAt c d hc hd) hs η.property j (i, j) y hy hP
  have hNear : T =ᶠ[𝓝 y] fun z => (c i p, z) :=
    ((d j).open_target.eventually_mem hy).mono (fun z hz => Prod.ext rfl ((d j).right_inv hz))
  have hD : HasFDerivAt (fun z : F => (c i p, z)) L y := by
    have hD' := (hasFDerivAt_const (𝕜 := ℝ) (c i p) y).prodMk (hasFDerivAt_id y)
    change HasFDerivAt (fun z : F => (c i p, z)) _ y at hD'
    exact hD'
  have hVal := h.eq_of_nhds
  change HolomorphicAtlasMap.chartFormPullback d P (fun q => (p, q)) s η.val j y =
    (η.val (i, j) (T y)).compContinuousLinearMap (fderiv ℝ T y) at hVal
  rw [hNear.eq_of_nhds, hNear.fderiv_eq (𝕜 := ℝ), hD.fderiv] at hVal
  exact hVal

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [CompleteSpace F] in
include hd ht in
/-- Pullback from the right factor evaluates its form on the vertical
projections of the original vectors. -/
theorem productSnd_chartFormPullback_at {n : ℕ}
    (η : smoothCompatibleChartForms d (A d) n) (i : I) (j : J) (z : E × F) (hz : z ∈ (P (i, j)).target) :
    HolomorphicAtlasMap.chartFormPullback P d Prod.snd t η.val (i, j) z =
      (η.val j z.2).compContinuousLinearMap S := by
  let T := d j ∘ Prod.snd ∘ (P (i, j)).symm
  have hP : (d j).symm z.2 ∈ (d j).source := (d j).map_target hz.2
  have h := (holomorphicProductCharts_snd c d hd).chartFormPullback_eventuallyEq
    hd ht η.property (i, j) j z hz hP
  have hNear : T =ᶠ[𝓝 z] Prod.snd := ((P (i, j)).open_target.eventually_mem hz).mono
    (fun _ hw => (d j).right_inv hw.2)
  have hVal := h.eq_of_nhds
  change HolomorphicAtlasMap.chartFormPullback P d Prod.snd t η.val (i, j) z =
    (η.val j (T z)).compContinuousLinearMap (fderiv ℝ T z) at hVal
  have hD : fderiv ℝ (Prod.snd : E × F → F) z = S :=
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.fderiv
  rw [hNear.eq_of_nhds, hNear.fderiv_eq (𝕜 := ℝ), hD] at hVal
  exact hVal

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
include ht in
/-- A class with zero right-fiber restriction has a representative
whose actual two-form restricts to zero on that fiber. -/
theorem exists_closedProductTwoFormRepresentative_zero_onRightFiber
    (o : M) (a : AtlasDeRhamTwo P (A P))
    (hZero : (holomorphicProductCharts_rightFiber c d hd o).deRhamTwoPullback hd
      (holomorphicProductCharts_transition_analyticAt c d hc hd) hs a = 0) :
    ∃ η : closedChartTwoForms P (A P), Submodule.Quotient.mk η = a ∧
      ∀ i, o ∈ (c i).source → ∀ j y, y ∈ (d j).target → ∀ u v : F,
        η.val (i, j) (c i o, y) ![(0, u), (0, v)] = 0 := by
  revert hZero
  refine Quotient.inductionOn a fun η hZero => ?_
  let hProd := holomorphicProductCharts_transition_analyticAt c d hc hd
  let ηR := (holomorphicProductCharts_rightFiber c d hd o).closedChartTwoFormsPullback hd hProd hs η
  let β := (holomorphicProductCharts_snd c d hd).closedChartTwoFormsPullback hProd hd ht ηR
  have hR : (Submodule.Quotient.mk ηR : AtlasDeRhamTwo d (A d)) = 0 := hZero
  have hB : (Submodule.Quotient.mk β : AtlasDeRhamTwo P (A P)) = 0 :=
    (congrArg ((holomorphicProductCharts_snd c d hd).deRhamTwoPullback hProd hd ht) hR).trans (map_zero _)
  refine ⟨η - β, ?_, fun i hi j y hy u v => ?_⟩
  · change (Submodule.Quotient.mk η : AtlasDeRhamTwo P (A P)) - Submodule.Quotient.mk β = _
    rw [hB, sub_zero]
    rfl
  · have hZ : (c i o, y) ∈ (P (i, j)).target := ⟨(c i).map_source hi, hy⟩
    have hV := productSnd_chartFormPullback_at hd ht ⟨ηR.val, ηR.property.1⟩ i j (c i o, y) hZ
    have hR' := productRightFiber_chartFormPullback_at hc hd hs o i hi ⟨η.val, η.property.1⟩ j y hy
    change β.val (i, j) (c i o, y) = (ηR.val j y).compContinuousLinearMap S at hV
    change ηR.val j y = (η.val (i, j) (c i o, y)).compContinuousLinearMap L at hR'
    change η.val (i, j) (c i o, y) ![(0, u), (0, v)] - β.val (i, j) (c i o, y) ![(0, u), (0, v)] = 0
    rw [hV, hR']
    apply sub_eq_zero.mpr
    simp only [compContinuousLinearMap_apply]
    have hVec : (L : F → E × F) ∘ (S : E × F → F) ∘ ![(0, u), (0, v)] = ![(0, u), (0, v)] := by
      funext k
      fin_cases k <;> rfl
    exact congrArg (η.val (i, j) (c i o, y)) hVec.symm

end

end Uniruledness.AbelianCover
