import Uniruledness.AbelianCover.MorseSingleCriticalSublevel
import Uniruledness.AbelianCover.MorseNegativeDiskAttachment
import Uniruledness.AbelianCover.SmoothMorseNormalForm

/-! The crossing of an actual Morse critical point retracts
onto the lower sublevel with an embedded disk of the Morse index. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section
open Classical

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- Distinct values of a finite set of critical points isolate
each critical value in a closed interval. -/
theorem exists_closed_height_interval_isolating_morse_critical_point
    (f : M → ℝ) (p : M) (hp : mfderiv (J ι) R f p = 0)
    (hFinite : {x | mfderiv (J ι) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J ι) R f x = 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, f x ∈ Icc (f p - ε) (f p + ε) →
      mfderiv (J ι) R f x = 0 → x = p := by
  let S := f '' ({x | mfderiv (J ι) R f x = 0} \ {p})
  have hS : IsClosed S := ((hFinite.subset sdiff_subset).image f).isClosed
  have hp' : f p ∈ Sᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (hDistinct hx.1 hp he)
  obtain ⟨ε, hε, hDisj⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.isOpen_compl.mem_nhds hp')
  refine ⟨ε, hε, fun x hx hF => ?_⟩
  by_contra hxp
  have hx' : f x ∈ closedBall (f p) ε := by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact hDisj hx' ⟨x, ⟨hF, hxp⟩, rfl⟩

set_option maxHeartbeats 13500000 in
/-- A compact-band Morse function with distinct values changes
its sublevel across a critical point by an embedded disk in the
negative eigenspace. The upper sublevel strongly retracts onto
the union, and the disk meets the lower sublevel only on its sphere. -/
theorem exists_morse_critical_cell_attachment (f : M → ℝ) (p : M)
    (hf : ContMDiff (J ι) R ∞ f) (hp : mfderiv (J ι) R f p = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := ι) f p) 0).det)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J ι) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J ι) R f x = 0}) :
    let H := morseTaylorMatrix (centeredMorseCoordinateFunction (I := ι) f p) 0
    ∃ hH : H.IsSymm,
      let N := EuclideanSpace ℝ {i // morseNegativeEigenvalue H hH i}
      ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧ ∃ e : C(closedBall (0 : N) (Real.sqrt a), M),
        IsClosedEmbedding e ∧
        (∀ x, f (e x) ≤ f p - a ↔ x.val ∈ sphere (0 : N) (Real.sqrt a)) ∧
        let U := f ⁻¹' Iic (f p + b)
        let K := f ⁻¹' Iic (f p - a) ∪ range e
        ∃ hKU : K ⊆ U,
          let j : C(K, U) := ⟨fun x => ⟨x.val, hKU x.property⟩, continuous_subtype_val.subtype_mk _⟩
          ∃ s : C(U, K), (ContinuousMap.id U).HomotopicRel (j.comp s) (Subtype.val ⁻¹' K) := by
  obtain ⟨ε, hε, hIsolate⟩ := exists_closed_height_interval_isolating_morse_critical_point f p hp hFinite hDistinct
  obtain ⟨hH, c, hcp, hc₀, hc, hci, hQ⟩ := exists_manifoldSmoothMorseNormalForm_with_signature f p hf hp hNondegenerate
  obtain ⟨a, ha, b, hb, hTarget, hKU, s, hS⟩ :=
    exists_morse_singleCritical_sublevel_deformation_retraction hf c hc hci hcp hc₀ hQ hε
      (hCompact (f p - ε) (f p + ε)) hIsolate
  obtain ⟨e, hEmb, hRange, _, hSphere⟩ := exists_morseChartNegativeDisk_attachment f c (f p) hQ ha.1.le hTarget
  refine ⟨hH, a, b, ha.1, hb.1, e, hEmb, hSphere, ?_⟩
  let U := f ⁻¹' Iic (f p + b)
  let L := f ⁻¹' Iic (f p - a)
  let Claim (D : Set M) : Prop :=
    ∃ hK : L ∪ D ⊆ U, let j : C(↥(L ∪ D), U) :=
      ⟨fun x => ⟨x.val, hK x.property⟩, continuous_subtype_val.subtype_mk _⟩
    ∃ s : C(U, ↥(L ∪ D)), (ContinuousMap.id U).HomotopicRel (j.comp s) (Subtype.val ⁻¹' (L ∪ D))
  have hClaim : Claim (morseChartNegativeDisk c a) := ⟨hKU, s, hS⟩
  exact hRange.symm ▸ hClaim

end

end Uniruledness.AbelianCover
