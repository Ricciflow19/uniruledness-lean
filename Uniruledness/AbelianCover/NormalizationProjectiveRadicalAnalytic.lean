import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold

/-!
# Analytic maps into the normalization in homogeneous radical coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

private theorem branchRadicalRatios_of_projective_eq (π : Equiv.Perm (Fin 4))
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (w : V)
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
/-- A continuous map into the normalization is holomorphic wherever its
vertex coordinates and a homogeneous representative of its radical factor
are given by holomorphic functions. -/
theorem NormalizationComplexAnalyticChart.analyticAt_of_radicalRepresentative
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : NormalizationComplexAnalyticChart) (f : X → normalizationComplexPoints)
    (x : X) (hx : f x ∈ A.chart.source) (hf : ContinuousAt f x)
    (i : MaximalChart) (b : X → V) (v : X → Fin 4 → ℂ)
    (hb : AnalyticAt ℂ b x) (hv : AnalyticAt ℂ v x)
    (hBase : ∀ᶠ t in 𝓝 x, normalizationComplexProjection (f t) = toricComplexVertexMap i (b t))
    (hRad : ∀ᶠ t in 𝓝 x, ∃ hn : v t ≠ 0, (f t).val.2 = Projectivization.mk ℂ (v t) hn) :
    AnalyticAt ℂ (A.chart ∘ f) x := by
  let G := A.chart ∘ f
  let a := toricComplexVertexMap
  have hA (z : V) : A.baseChart z = a A.baseIndex z := by
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    apply Subtype.ext
    exact (A.baseChart_schemePoint z).symm.trans (toricComplexVertexMap_schemePoint A.baseIndex z)
  obtain ⟨T, hT⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.2 i A.baseIndex
  let R (t : X) (j : Fin 3) := v t (A.radicalOrder j.castSucc) / v t (A.radicalOrder 3)
  have hNear : ∀ᶠ t in 𝓝 x,
      f t ∈ A.chart.source ∧
      a i (b t) = a A.baseIndex (A.decode (G t)).1 ∧
      v t (A.radicalOrder 3) ≠ 0 ∧ R t = (A.decode (G t)).2 := by
    filter_upwards [hf.eventually (A.chart.open_source.eventually_mem hx), hBase, hRad] with t ht htb htr
    obtain ⟨hn, hr⟩ := htr
    have hInv : A.chart.symm (G t) = f t := A.chart.left_inv ht
    have hB := A.base_coordinate (G t) (A.chart.map_source ht)
    rw [hInv, htb, hA] at hB
    have hR := A.radical_coordinate (G t) (A.chart.map_source ht)
    rw [hInv, hr] at hR
    exact ⟨ht, hB, branchRadicalRatios_of_projective_eq A.radicalOrder (v t) hn _ hR⟩
  have hCoords : ∀ᶠ t in 𝓝 x, (T (b t), R t) = A.decode (G t) := by
    filter_upwards [hNear] with t ht
    have hEq := (hT (b t) ⟨(A.decode (G t)).1, ht.2.1.symm⟩).1
    exact Prod.ext ((toricComplexVertexMap_openEmbedding A.baseIndex).injective
      (hEq.trans ht.2.1)) ht.2.2.2
  have hBaseA : AnalyticAt ℂ (T ∘ b) x := by
    have h := hNear.self_of_nhds.2.1
    exact ((hT (b x) ⟨_, h.symm⟩).2).comp hb
  have hRadA : AnalyticAt ℂ R x := by
    apply AnalyticAt.pi
    intro j
    let p₁ : (Fin 4 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (A.radicalOrder j.castSucc)
    let p₂ : (Fin 4 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (A.radicalOrder 3)
    exact ((p₁.analyticAt _).comp hv).div ((p₂.analyticAt _).comp hv) hNear.self_of_nhds.2.2.1
  have hEnc : AnalyticAt ℂ A.encode (T (b x), R x) := by
    rw [hCoords.self_of_nhds]
    exact A.encode_analytic _ (A.chart.map_source hx)
  have hEq : (fun t => A.encode (T (b t), R t)) =ᶠ[𝓝 x] G := by
    filter_upwards [hCoords, hNear] with t ht hSource
    rw [ht]
    exact A.encode_decode _ (A.chart.map_source hSource.1)
  exact (AnalyticAt.comp (f := fun t => (T (b t), R t)) (g := A.encode) (x := x)
    hEnc (hBaseA.prod hRadA)).congr hEq

end

end Uniruledness.AbelianCover
