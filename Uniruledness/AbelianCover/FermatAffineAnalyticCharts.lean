import Uniruledness.AbelianCover.FermatAnalyticLocalChart
import Uniruledness.AbelianCover.LocalInverseCharts

/-!
# Open analytic graph charts of the Fermat curve
-/

namespace Uniruledness.AbelianCover

open Complex Filter Set Topology
open scoped Topology

noncomputable section

/-- The affine Fermat curve with its complex subspace topology. -/
abbrev affineFermatComplexCurve := {v : ℂ × ℂ // v.1 ^ 3 + v.2 ^ 3 = -1}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Turn any local analytic graph of the Fermat equation into an
open chart with the first projection as its coordinate map. -/
theorem affineFermatComplexCurve_graphChart_of_graph (p : affineFermatComplexCurve)
    (ψ : ℂ → ℂ) (hψ : ψ p.val.1 = p.val.2)
    (hAna : ∀ᶠ z in 𝓝 p.val.1, AnalyticAt ℂ ψ z)
    (hEq : ∀ᶠ v : ℂ × ℂ in 𝓝 p.val, v.1 ^ 3 + v.2 ^ 3 = -1 ↔ v.2 = ψ v.1) :
    ∃ e : OpenPartialHomeomorph affineFermatComplexCurve ℂ,
      p ∈ e.source ∧ (e : affineFermatComplexCurve → ℂ) = (fun q => q.val.1) ∧
      (∀ᶠ z in 𝓝 p.val.1, AnalyticAt ℂ ψ z ∧ (e.symm z).val = (z, ψ z)) := by
  classical
  let a := p.val.1
  let graph (z : ℂ) := (z, ψ z)
  have hGraph₀ : graph a = p.val := Prod.ext rfl hψ
  have hGraphCont (z : ℂ) (hz : AnalyticAt ℂ ψ z) : ContinuousAt graph z :=
    continuousAt_id.prodMk hz.continuousAt
  have hEqGraph : ∀ᶠ z in 𝓝 a, z ^ 3 + ψ z ^ 3 = -1 := by
    have hT : Tendsto graph (𝓝 a) (𝓝 p.val) := hGraph₀ ▸ hGraphCont a hAna.self_of_nhds
    exact (hT.eventually hEq).mono fun _ h => h.mpr rfl
  let d (z : ℂ) : affineFermatComplexCurve := if h : z ^ 3 + ψ z ^ 3 = -1 then ⟨graph z, h⟩ else p
  let f (q : affineFermatComplexCurve) := q.val.1
  have hNearF : ∀ᶠ q in 𝓝 p, ContinuousAt f q ∧ d (f q) = q := by
    have hT : Tendsto (Subtype.val : affineFermatComplexCurve → ℂ × ℂ) (𝓝 p) (𝓝 p.val) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hT.eventually hEq] with q hq
    have he : q.val.2 = ψ q.val.1 := hq.mp q.property
    have hSol : q.val.1 ^ 3 + ψ q.val.1 ^ 3 = -1 := he ▸ q.property
    refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, Subtype.ext ?_⟩
    change (d q.val.1).val = q.val
    simp only [d, dif_pos hSol]
    exact Prod.ext rfl he.symm
  obtain ⟨U, hU, hOpen, ha⟩ := mem_nhds_iff.mp (hAna.and hEqGraph)
  have hEqD (z : ℂ) (hz : z ∈ U) : (d z).val = graph z := by
    simp only [d, dif_pos (hU hz).2]
  have hNearD : ∀ᶠ z in 𝓝 a, ContinuousAt d z ∧ f (d z) = z := by
    filter_upwards [hOpen.eventually_mem ha] with z hz
    have hNear : (fun w => (d w).val) =ᶠ[𝓝 z] graph :=
      (hOpen.eventually_mem hz).mono fun w hw => hEqD w hw
    have hVal : ContinuousAt (fun w => (d w).val) z :=
      (hGraphCont z (hU hz).1).congr_of_eventuallyEq hNear
    refine ⟨(tendsto_subtype_rng (f := d)).mpr hVal, ?_⟩
    exact congrArg Prod.fst (hEqD z hz)
  have hBase : d a = p := hNearF.self_of_nhds.2
  obtain ⟨e, hP, _, hF, hD⟩ :=
    openChart_of_eventually_inverse (rfl : f p = a) hBase hNearF hNearD
  refine ⟨e, hP, hF, ?_⟩
  filter_upwards [hOpen.eventually_mem ha] with z hz
  exact ⟨(hU hz).1, by rw [hD]; exact hEqD z hz⟩

/-- The first projection is an open graph chart near every affine
Fermat point with nonzero second coordinate. -/
theorem affineFermatComplexCurve_has_graphChart (p : affineFermatComplexCurve)
    (hp : p.val.2 ≠ 0) :
    ∃ (e : OpenPartialHomeomorph affineFermatComplexCurve ℂ) (ψ : ℂ → ℂ),
      p ∈ e.source ∧ (e : affineFermatComplexCurve → ℂ) = (fun q => q.val.1) ∧
      (∀ᶠ z in 𝓝 p.val.1, AnalyticAt ℂ ψ z ∧ (e.symm z).val = (z, ψ z)) := by
  obtain ⟨ψ, hψ, hAna, hEq⟩ := fermat_localAnalyticGraph p.property hp
  obtain ⟨e, hP, hF, hD⟩ := affineFermatComplexCurve_graphChart_of_graph p ψ hψ hAna hEq
  exact ⟨e, ψ, hP, hF, hD⟩

end

end Uniruledness.AbelianCover
