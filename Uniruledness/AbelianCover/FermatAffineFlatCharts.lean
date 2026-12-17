import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Uniruledness.AbelianCover.FermatProjectiveComplexCharts

/-!
# Flat local coordinates on the actual projective Fermat curve
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped Topology

noncomputable section

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The primitive of the Fermat one-form provides an open
coordinate near any affine graph point. The graph used to compute
the derivative is the inverse of the first projection chart. -/
theorem affineFermatComplexCurve_has_flatChart (p : affineFermatComplexCurve)
    (hp : p.val.2 ≠ 0) :
    ∃ (e g : OpenPartialHomeomorph affineFermatComplexCurve ℂ) (ψ Φ : ℂ → ℂ),
      p ∈ e.source ∧ p ∈ g.source ∧
      (e : affineFermatComplexCurve → ℂ) = (fun q => Φ q.val.1) ∧
      (g : affineFermatComplexCurve → ℂ) = (fun q => q.val.1) ∧
      Φ p.val.1 = 0 ∧
      (∀ᶠ z in 𝓝 p.val.1, (g.symm z).val = (z, ψ z) ∧ AnalyticAt ℂ ψ z ∧
        HasDerivAt Φ (ψ z - z * deriv ψ z) z) := by
  obtain ⟨ψ, Φ, r, hψ, hr, hΦ, hBall, hD, hNZ, hGraph⟩ :=
    fermat_localDifferential_has_primitive_and_graph p.property hp
  let a := p.val.1
  have hNear : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
      HasDerivAt Φ (ψ z - z * deriv ψ z) z := by
    filter_upwards [ball_mem_nhds a hr] with z hz
    exact hBall z hz
  have hAnalytic : AnalyticAt ℂ ψ a := hNear.self_of_nhds.1
  have hC : ContinuousAt (fun z => ψ z - z * deriv ψ z) a :=
    hAnalytic.continuousAt.sub (continuousAt_id.mul hAnalytic.deriv.continuousAt)
  have hStrict := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (hNear.mono (fun _ h => h.2.2)) hC
  have hDerivative := hStrict.hasDerivAt.unique hD
  rw [hDerivative] at hStrict
  have hNonzero : (-1 : ℂ) / p.val.2 ^ 2 ≠ 0 := hD.deriv ▸ hNZ
  have hStrictF := hStrict.hasStrictFDerivAt_equiv hNonzero
  let c := hStrictF.toOpenPartialHomeomorph Φ
  have hc : a ∈ c.source := hStrictF.mem_toOpenPartialHomeomorph_source
  have hCoe : (c : ℂ → ℂ) = Φ := hStrictF.toOpenPartialHomeomorph_coe
  obtain ⟨g, hg, hG, hInv⟩ := affineFermatComplexCurve_graphChart_of_graph p ψ hψ
    (hNear.mono (fun _ h => h.1)) hGraph
  let e := g.trans c
  have hE : p ∈ e.source := by
    change p ∈ (g.trans c).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hg, ?_⟩
    change g p ∈ c.source
    rw [congrFun hG p]
    exact hc
  have hMap : (e : affineFermatComplexCurve → ℂ) = fun q => Φ q.val.1 := by
    funext q
    change c (g q) = Φ q.val.1
    rw [congrFun hCoe (g q), congrFun hG q]
  refine ⟨e, g, ψ, Φ, hE, hg, hMap, hG, hΦ, ?_⟩
  filter_upwards [hInv, hNear] with _ hi hn
  exact ⟨hi.2, hn.1, hn.2.2⟩

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each projective Fermat point admits a local coordinate given
by a primitive of the standard Fermat differential in its cyclic
affine chart. -/
theorem fermatProjectiveComplexCurve_has_flatChart (q : fermatProjectiveComplexCurve) :
    ∃ (i : Fin 3) (p : affineFermatComplexCurve)
      (e : OpenPartialHomeomorph fermatProjectiveComplexCurve ℂ)
      (ψ Φ : ℂ → ℂ),
      fermatProjectiveCyclicChart i p = q ∧ q ∈ e.source ∧ e q = 0 ∧
      Φ p.val.1 = 0 ∧
      (∀ᶠ z in 𝓝 p.val.1, HasDerivAt Φ (ψ z - z * deriv ψ z) z) := by
  obtain ⟨i, p, rfl, hp⟩ := fermatProjectiveComplexCurve_has_cyclicGraphPoint q
  obtain ⟨g, _, ψ, Φ, hg, _, hG, _, hΦ, hNear⟩ := affineFermatComplexCurve_has_flatChart p hp
  letI : Nonempty affineFermatComplexCurve := ⟨p⟩
  let f := fermatProjectiveCyclicChart i
  let hf := fermatProjectiveCyclicChart_isOpenEmbedding i
  let C := hf.toOpenPartialHomeomorph f
  let e := C.symm.trans g
  refine ⟨i, p, e, ψ, Φ, rfl, ?_, ?_, hΦ, hNear.mono (fun _ h => h.2.2)⟩
  · change f p ∈ (C.symm.trans g).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change f p ∈ C.target
      rw [hf.toOpenPartialHomeomorph_target]
      exact mem_range_self p
    · change C.symm (f p) ∈ g.source
      rwa [hf.toOpenPartialHomeomorph_left_inv f]
  · change g (C.symm (f p)) = 0
    rw [hf.toOpenPartialHomeomorph_left_inv f, congrFun hG p, hΦ]

end

end Uniruledness.AbelianCover
