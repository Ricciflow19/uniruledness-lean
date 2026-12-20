import Uniruledness.AbelianCover.NormalizationFixedRealManifold
import Uniruledness.AbelianCover.RealIncidenceBaseChartTransitions

/-!
# Smooth encoding in the analytic normalization charts using real smooth input
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev R := Fin 4 → ℂ

/-- The base map of an analytic normalization chart is its specified
ordinary complex toric vertex map. -/
theorem NormalizationComplexAnalyticChart.baseChart_eq_vertexMap (A : NormalizationComplexAnalyticChart) :
    A.baseChart = toricComplexVertexMap A.baseIndex := by
  funext r
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
  exact Subtype.ext ((A.baseChart_schemePoint r).symm.trans (toricComplexVertexMap_schemePoint A.baseIndex r))

private theorem branchRadicalRatios_of_projective_eq (π : Equiv.Perm (Fin 4))
    (v : R) (hv : v ≠ 0) (w : V)
    (h : Projectivization.mk ℂ v hv = branchComplexProjectiveChart π w) :
    v (π 3) ≠ 0 ∧ (fun j : Fin 3 => v (π j.castSucc) / v (π 3)) = w := by
  rw [branchComplexProjectiveChart_eq_mk_radicalVector] at h
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have hScale (j : Fin 4) : v j = (s : ℂ) * branchComplexRadicalVector π w j :=
    (congrFun hs j).symm
  have hDenom : v (π 3) = s := by rw [hScale, branchComplexRadicalVector_denominator, mul_one]
  refine ⟨hDenom ▸ s.ne_zero, ?_⟩
  funext j
  rw [hDenom, hScale, branchComplexRadicalVector_numerator, mul_comm, mul_div_cancel_right₀ _ s.ne_zero]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A real smooth map into the normalization is smooth in its analytic
charts whenever the local base coordinates and a homogeneous radical
representative are real smooth functions. -/
theorem NormalizationComplexAnalyticChart.contDiffAt_of_radicalRepresentative
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : NormalizationComplexAnalyticChart) (f : X → normalizationComplexPoints)
    (x : X) (hx : f x ∈ A.chart.source) (hf : ContinuousAt f x)
    (i : MaximalChart) (b : X → V) (v : X → R)
    (hb : ContDiffAt ℝ ∞ b x) (hv : ContDiffAt ℝ ∞ v x)
    (hBase : ∀ᶠ t in 𝓝 x, normalizationComplexProjection (f t) = toricComplexVertexMap i (b t))
    (hRad : ∀ᶠ t in 𝓝 x, ∃ hn : v t ≠ 0, (f t).val.2 = Projectivization.mk ℂ (v t) hn) :
    ContDiffAt ℝ ∞ (A.chart ∘ f) x := by
  let G := A.chart ∘ f
  let a := toricComplexVertexMap
  obtain ⟨T, hT⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.2 i A.baseIndex
  let r (t : X) (j : Fin 3) := v t (A.radicalOrder j.castSucc) / v t (A.radicalOrder 3)
  have hNear : ∀ᶠ t in 𝓝 x,
      f t ∈ A.chart.source ∧
      a i (b t) = a A.baseIndex (A.decode (G t)).1 ∧
      v t (A.radicalOrder 3) ≠ 0 ∧ r t = (A.decode (G t)).2 := by
    filter_upwards [hf.eventually (A.chart.open_source.eventually_mem hx), hBase, hRad] with t ht htb htr
    obtain ⟨hn, hr⟩ := htr
    have hInv : A.chart.symm (G t) = f t := A.chart.left_inv ht
    have hB := A.base_coordinate (G t) (A.chart.map_source ht)
    rw [hInv, htb, A.baseChart_eq_vertexMap] at hB
    have hR := A.radical_coordinate (G t) (A.chart.map_source ht)
    rw [hInv, hr] at hR
    exact ⟨ht, hB, branchRadicalRatios_of_projective_eq A.radicalOrder (v t) hn _ hR⟩
  have hCoords : ∀ᶠ t in 𝓝 x, (T (b t), r t) = A.decode (G t) := by
    filter_upwards [hNear] with t ht
    have hEq := (hT (b t) ⟨(A.decode (G t)).1, ht.2.1.symm⟩).1
    exact Prod.ext ((toricComplexVertexMap_openEmbedding A.baseIndex).injective
      (hEq.trans ht.2.1)) ht.2.2.2
  have hBaseA : ContDiffAt ℝ ∞ (T ∘ b) x := by
    have h := hNear.self_of_nhds.2.1
    have hAna := (hT (b x) ⟨_, h.symm⟩).2
    have hSmooth := (hAna.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
    exact hSmooth.comp x hb
  have hRadA : ContDiffAt ℝ ∞ r x := by
    apply contDiffAt_pi.mpr
    intro j
    let p₁ : R →L[ℂ] ℂ := ContinuousLinearMap.proj (A.radicalOrder j.castSucc)
    let p₂ : R →L[ℂ] ℂ := ContinuousLinearMap.proj (A.radicalOrder 3)
    have h1 := (p₁.restrictScalars ℝ).contDiff.contDiffAt.comp x hv
    have h2 := (p₂.restrictScalars ℝ).contDiff.contDiffAt.comp x hv
    have hh := h1.mul (h2.inv hNear.self_of_nhds.2.2.1)
    change ContDiffAt ℝ ∞ (fun t => p₁ (v t) / p₂ (v t)) x
    simp only [div_eq_mul_inv]
    exact hh
  have hEnc : ContDiffAt ℝ ∞ A.encode (T (b x), r x) := by
    rw [hCoords.self_of_nhds]
    exact ((A.encode_analytic _ (A.chart.map_source hx)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hEq : (fun t => A.encode (T (b t), r t)) =ᶠ[𝓝 x] G := by
    filter_upwards [hCoords, hNear] with t ht hSource
    rw [ht]
    exact A.encode_decode _ (A.chart.map_source hSource.1)
  have hSmooth := hEnc.comp x (hBaseA.prodMk hRadA)
  exact hSmooth.congr_of_eventuallyEq hEq.symm

end

end Uniruledness.AbelianCover
