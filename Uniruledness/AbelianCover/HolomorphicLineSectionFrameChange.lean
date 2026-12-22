import Uniruledness.AbelianCover.HermitianLineCurvatureClassFrame
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization

/-!
# Identifying line transitions using their canonical sections
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : I → OpenPartialHomeomorph M E} {g h : I → I → E → ℂ}

/-- Unit multiples of section coefficients give a change of line frames
when the sections are nonzero on a dense set. -/
theorem ChartHolomorphicLineSection.frameChange_of_unit_multiple
    (s : ChartHolomorphicLineSection c g) (t : ChartHolomorphicLineSection c h)
    (u : I → E → ℂ)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, ContinuousAt (g i j) x)
    (hh : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, ContinuousAt (h i j) x)
    (hu : ∀ i, ∀ x ∈ (c i).target, ContinuousAt (u i) x)
    (hCoeff : ∀ i q, q ∈ (c i).source → s.coefficient i (c i q) = u i (c i q) * t.coefficient i (c i q))
    {D : Set M} (hD : Dense D)
    (hNonzero : ∀ i q, q ∈ (c i).source → q ∈ D → t.coefficient i (c i q) ≠ 0)
    (i j : I) (p : M) (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) :
    g i j (c i p) * u i (c i p) = u j (c j p) * h i j (c i p) := by
  have hcI := (c i).continuousAt hi
  have hcJ := (c j).continuousAt hj
  have hSrc : c i p ∈ ((c i).symm.trans (c j)).source := by
    change c i p ∈ (c i).target ∧ (c i).symm (c i p) ∈ (c j).source
    rw [(c i).left_inv hi]
    exact ⟨(c i).map_source hi, hj⟩
  let L (q : M) := g i j (c i q) * u i (c i q)
  let R (q : M) := u j (c j q) * h i j (c i q)
  have hL : ContinuousAt L p := ((hg i j _ hSrc).comp hcI).mul ((hu i _ ((c i).map_source hi)).comp hcI)
  have hR : ContinuousAt R p := ((hu j _ ((c j).map_source hj)).comp hcJ).mul ((hh i j _ hSrc).comp hcI)
  have hNear : L =ᶠ[𝓝[D] p] R := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((c i).open_source.eventually_mem hi),
      mem_nhdsWithin_of_mem_nhds ((c j).open_source.eventually_mem hj), self_mem_nhdsWithin] with q hqi hqj hqD
    have hs := s.transition i j q hqi hqj
    rw [hCoeff i q hqi, hCoeff j q hqj, t.transition i j q hqi hqj, ← mul_assoc, ← mul_assoc] at hs
    exact (mul_right_cancel₀ (hNonzero i q hqi hqD) hs).symm
  letI : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD p)
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hNear.symm)

end

end Uniruledness.AbelianCover
