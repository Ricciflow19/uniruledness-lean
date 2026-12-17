import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDeckPullback

/-!
# Deck action laws and compatibility with restriction
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace
open scoped Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev D (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (D p).chart

private theorem chartSource (p : Z) : p ∈ (c p).source :=
  (normalizationComplexPoint_has_analyticChart p).choose_spec

private theorem section_ext {U : Opens Z} {b d : holomorphicCotangentSections c U}
    (h : ∀ i x, x ∈ cotangentChartDomain c U i →
      holomorphicCotangentCoordinates c U b i x = holomorphicCotangentCoordinates c U d i x) :
    b = d := by
  apply Subtype.ext
  funext i x
  exact (holomorphicCotangentCoordinates_apply c U b i x.val x.property).symm.trans
    ((h i x.val x.property).trans (holomorphicCotangentCoordinates_apply c U d i x.val x.property))

set_option maxHeartbeats 8700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity deck element acts trivially on each invariant open. -/
theorem normalizationAnalyticCotangentDeckPullback_one (U : Opens Z)
    (hU : MapsTo (fun p : Z => (1 : NormalizationComplexDeckGroup) • p) (U : Set Z) U)
    (b : holomorphicCotangentSections c U) :
    normalizationAnalyticCotangentDeckPullback 1 U hU b = b := by
  apply section_ext
  intro i x hx
  let P := c i ∘ (fun p : Z => (1 : NormalizationComplexDeckGroup) • p) ∘ (c i).symm
  have hi : (1 : NormalizationComplexDeckGroup) • (c i).symm x ∈ (c i).source := by
    rw [one_smul]
    exact (c i).map_target hx.1
  have hNear : P =ᶠ[𝓝 x] (id : V → V) := by
    filter_upwards [(c i).open_target.eventually_mem hx.1] with y hy
    change c i ((1 : NormalizationComplexDeckGroup) • (c i).symm y) = y
    rw [one_smul, (c i).right_inv hy]
  have h := normalizationAnalyticCotangentDeckPullback_apply_chart 1 U hU b i i x hx hi
  change holomorphicCotangentCoordinates c U (normalizationAnalyticCotangentDeckPullback 1 U hU b) i x =
    (holomorphicCotangentCoordinates c U b i (P x)).comp (fderiv ℂ P x) at h
  rw [h, hNear.eq_of_nhds, hNear.fderiv_eq (𝕜 := ℂ), fderiv_id]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of deck pullbacks reverses the order of the maps. -/
theorem normalizationAnalyticCotangentDeckPullback_comp
    (g h : NormalizationComplexDeckGroup) (U : Opens Z)
    (hg : MapsTo (fun p : Z => g • p) (U : Set Z) U)
    (hh : MapsTo (fun p : Z => h • p) (U : Set Z) U)
    (hhg : MapsTo (fun p : Z => (h * g) • p) (U : Set Z) U)
    (b : holomorphicCotangentSections c U) :
    normalizationAnalyticCotangentDeckPullback (h * g) U hhg b =
      normalizationAnalyticCotangentDeckPullback g U hg
        (normalizationAnalyticCotangentDeckPullback h U hh b) := by
  apply section_ext
  intro i x hx
  let j := g • (c i).symm x
  let k := h • j
  let P := c j ∘ (fun p : Z => g • p) ∘ (c i).symm
  let Q := c k ∘ (fun p : Z => h • p) ∘ (c j).symm
  let R := c k ∘ (fun p : Z => (h * g) • p) ∘ (c i).symm
  have hJ : j ∈ (c j).source := chartSource j
  have hK : k ∈ (c k).source := chartSource k
  have hInv : (c j).symm (P x) = j := (c j).left_inv hJ
  have hPU : P x ∈ cotangentChartDomain c U j := by
    refine ⟨(c j).map_source hJ, ?_⟩
    change (c j).symm (P x) ∈ U
    rw [hInv]
    exact hg hx.2
  have hK' : (h * g) • (c i).symm x ∈ (c k).source := by
    rw [mul_smul]
    exact hK
  have hK'' : h • (c j).symm (P x) ∈ (c k).source := by
    rw [hInv]
    exact hK
  have hCont : ContinuousAt ((fun p : Z => g • p) ∘ (c i).symm) x :=
    (continuous_const_smul g).continuousAt.comp ((c i).symm.continuousAt hx.1)
  have hNear : R =ᶠ[𝓝 x] Q ∘ P := by
    filter_upwards [hCont.eventually ((c j).open_source.eventually_mem hJ)] with y hy
    have hJy : g • (c i).symm y ∈ (c j).source := hy
    change c k ((h * g) • (c i).symm y) = c k (h • (c j).symm (c j (g • (c i).symm y)))
    rw [(c j).left_inv hJy, mul_smul]
  have hDP : AnalyticAt ℂ P x :=
    (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j x hx.1 hJ
  have hDQ : AnalyticAt ℂ Q (P x) :=
    (normalizationDeck_holomorphicAtlasChartMap h).analyticAt j k (P x) hPU.1 hK''
  have hChain : fderiv ℂ R x = (fderiv ℂ Q (P x)).comp (fderiv ℂ P x) :=
    (hNear.fderiv_eq (𝕜 := ℂ)).trans (fderiv_comp x hDQ.differentiableAt hDP.differentiableAt)
  rw [normalizationAnalyticCotangentDeckPullback_apply_chart (h * g) U hhg b i k x hx hK',
    normalizationAnalyticCotangentDeckPullback_apply_chart g U hg _ i j x hx hJ]
  change (holomorphicCotangentCoordinates c U b k (R x)).comp (fderiv ℂ R x) =
    (holomorphicCotangentCoordinates c U (normalizationAnalyticCotangentDeckPullback h U hh b) j (P x)).comp
      (fderiv ℂ P x)
  rw [normalizationAnalyticCotangentDeckPullback_apply_chart h U hh b j k (P x) hPU hK'']
  change (holomorphicCotangentCoordinates c U b k (R x)).comp (fderiv ℂ R x) =
    ((holomorphicCotangentCoordinates c U b k (Q (P x))).comp (fderiv ℂ Q (P x))).comp (fderiv ℂ P x)
  rw [hNear.eq_of_nhds, hChain, ContinuousLinearMap.comp_assoc]
  rfl

private theorem restrict_coord {U W : Opens Z} (h : U ≤ W)
    (b : holomorphicCotangentSections c W) (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c U i) :
    holomorphicCotangentCoordinates c U (holomorphicCotangentRestrict c h b) i x =
      holomorphicCotangentCoordinates c W b i x := by
  rw [holomorphicCotangentCoordinates_apply c U _ i x hx,
    holomorphicCotangentCoordinates_apply c W b i x (cotangentChartDomain_mono c h i hx)]
  rfl

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting an analytic cotangent section commutes with deck pullback. -/
theorem normalizationAnalyticCotangentDeckPullback_restrict
    (g : NormalizationComplexDeckGroup) {U W : Opens Z} (h : U ≤ W)
    (hU : MapsTo (fun p : Z => g • p) (U : Set Z) U)
    (hW : MapsTo (fun p : Z => g • p) (W : Set Z) W)
    (b : holomorphicCotangentSections c W) :
    holomorphicCotangentRestrict c h (normalizationAnalyticCotangentDeckPullback g W hW b) =
      normalizationAnalyticCotangentDeckPullback g U hU (holomorphicCotangentRestrict c h b) := by
  apply section_ext
  intro i x hx
  let j := g • (c i).symm x
  let P := c j ∘ (fun p : Z => g • p) ∘ (c i).symm
  have hj : j ∈ (c j).source := chartSource j
  have hPU : P x ∈ cotangentChartDomain c U j := by
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm (c j j) ∈ U
    rw [(c j).left_inv hj]
    exact hU hx.2
  rw [restrict_coord h _ i x hx,
    normalizationAnalyticCotangentDeckPullback_apply_chart g W hW b i j x
      (cotangentChartDomain_mono c h i hx) hj,
    normalizationAnalyticCotangentDeckPullback_apply_chart g U hU _ i j x hx hj]
  change (holomorphicCotangentCoordinates c W b j (P x)).comp (fderiv ℂ P x) =
    (holomorphicCotangentCoordinates c U (holomorphicCotangentRestrict c h b) j (P x)).comp (fderiv ℂ P x)
  rw [restrict_coord h b j (P x) hPU]

end

end Uniruledness.AbelianCover
