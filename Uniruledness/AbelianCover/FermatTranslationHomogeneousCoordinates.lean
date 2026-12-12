import Uniruledness.AbelianCover.FermatProjectiveTranslationAtlas

/-!
# Homogeneous representatives in Fermat translation coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V := Fin 3 → ℂ

/-- Normalize a representative of a Fermat point by its coordinate (i). -/
def fermatNormalizedRepresentative (i : Fin 3) (q : E) : V :=
  fun k => q.val.rep k / q.val.rep i

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedRepresentative_eq (i : Fin 3) (q : E) (r : V) (hr : r ≠ 0)
    (hRep : q.val = Projectivization.mk ℂ r hr) (hOne : r i = 1) :
    q.val.rep i ≠ 0 ∧ fermatNormalizedRepresentative i q = r := by
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    ((Projectivization.mk_rep q.val).trans hRep)
  have hAt (j : Fin 3) : q.val.rep j = (s : ℂ) * r j := (congrFun hs j).symm
  refine ⟨?_, ?_⟩
  · rw [hAt, hOne, mul_one]
    exact s.ne_zero
  · ext j
    change q.val.rep j / q.val.rep i = r j
    rw [hAt j, hAt i, hOne, mul_one, mul_comm, mul_div_cancel_right₀ _ s.ne_zero]

/-- The diagonal coordinate used by a translation chart is nonzero
at every point in the chart. -/
theorem FermatProjectiveTranslationChart.representative_pivot_ne_zero (C : FermatProjectiveTranslationChart)
    (q : E) (hq : q ∈ C.chart.source) : q.val.rep C.index ≠ 0 := by
  obtain ⟨r, _, hRep, hOne, _⟩ :=
    C.inverse_has_analytic_representative (C.chart q) (C.chart.map_source hq)
  obtain ⟨hn, he⟩ := hRep.self_of_nhds
  rw [C.chart.left_inv hq] at he
  exact (normalizedRepresentative_eq C.index q _ hn he (hOne _)).1

/-- Normalized representatives are holomorphic in the translation chart. -/
theorem FermatProjectiveTranslationChart.normalizedRepresentative_analyticAt
    (C : FermatProjectiveTranslationChart) (z : ℂ) (hz : z ∈ C.chart.target) :
    AnalyticAt ℂ (fermatNormalizedRepresentative C.index ∘ C.chart.symm) z ∧
      deriv (fun w => fermatNormalizedRepresentative C.index (C.chart.symm w) (C.index + 1)) z ≠ 0 := by
  obtain ⟨r, hR, hRep, hOne, hDeriv⟩ := C.inverse_has_analytic_representative z hz
  have hNear : r =ᶠ[𝓝 z] fermatNormalizedRepresentative C.index ∘ C.chart.symm := by
    filter_upwards [hRep] with w hw
    obtain ⟨hn, he⟩ := hw
    exact (normalizedRepresentative_eq C.index _ _ hn he (hOne w)).2.symm
  refine ⟨hR.congr hNear, ?_⟩
  have hCoord := hNear.fun_comp (fun r : V => r (C.index + 1))
  exact fun h => hDeriv (hCoord.deriv_eq.trans h)

theorem fermatNormalizedRepresentative_pivot (i : Fin 3) (q : E) (hi : q.val.rep i ≠ 0) :
    fermatNormalizedRepresentative i q i = 1 :=
  div_self hi

end

end Uniruledness.AbelianCover
