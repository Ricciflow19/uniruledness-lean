import Uniruledness.AbelianCover.CompactImmersionSmoothRetraction

/-! A smooth retraction onto a native manifold has surjective derivative
near its fixed image. Surjectivity is open in coordinates. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D E M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A surjective linear map with finite-dimensional target stays
surjective on an operator-norm neighborhood. -/
theorem eventually_surjective_continuousLinearMap
    {L : E →L[ℝ] D} (hL : Surjective L) :
    ∀ᶠ A : E →L[ℝ] D in 𝓝 L, Surjective A := by
  obtain ⟨B, hB⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hInv : (L.comp B).IsInvertible := by rw [hB]; exact ⟨ContinuousLinearEquiv.refl ℝ D, rfl⟩
  have hC : ContinuousAt (fun A : E →L[ℝ] D => A.comp B) L :=
    (continuous_id.clm_comp continuous_const).continuousAt
  have hEv : ∀ᶠ A in 𝓝 L, (A.comp B).IsInvertible := hC.eventually hInv.eventually_nhds
  exact hEv.mono fun A hA y => by
    obtain ⟨x, hx⟩ := hA.surjective y
    exact ⟨B x, hx⟩

set_option maxHeartbeats 2700000 in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The derivative of the Euclidean coordinate expression factors
through the manifold derivative. -/
theorem fderiv_extChartAt_comp_eq
    {r : E → M} {x : E} {p : M}
    (hr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r x)
    (hx : r x ∈ (extChartAt 𝓘(ℝ, D) p).source) :
    fderiv ℝ (extChartAt 𝓘(ℝ, D) p ∘ r) x =
      (mvfderiv 𝓘(ℝ, D) (extChartAt 𝓘(ℝ, D) p) (r x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r x) := by
  have hc : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ (extChartAt 𝓘(ℝ, D) p) (r x) :=
    contMDiffAt_extChartAt' (by simpa using hx)
  ext v
  have h := mvfderiv_comp_apply x (hc.mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp)) (show TangentSpace 𝓘(ℝ, E) x from v)
  rw [mvfderiv_eq_fderiv] at h
  exact h

/-- A target chart preserves surjectivity of the derivative. -/
theorem fderiv_extChartAt_comp_surjective
    {r : E → M} {x : E} {p : M}
    (hr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r x)
    (hx : r x ∈ (extChartAt 𝓘(ℝ, D) p).source)
    (h : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r x)) :
    Surjective (fderiv ℝ (extChartAt 𝓘(ℝ, D) p ∘ r) x) := by
  rw [fderiv_extChartAt_comp_eq hr hx]
  exact (isInvertible_mfderiv_extChartAt hx).surjective.comp h

set_option maxHeartbeats 3800000 in
/-- Surjectivity of the manifold derivative is open on the smooth
domain of a map into a native manifold. -/
theorem eventually_surjective_mfderiv
    {r : E → M} {x : E} {U : Set E} (hU : IsOpen U) (hxU : x ∈ U)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r U)
    (hx : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r x)) :
    ∀ᶠ y in 𝓝 x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r y) := by
  let p := r x
  let c := extChartAt 𝓘(ℝ, D) p
  have hxS : r x ∈ c.source := mem_extChartAt_source p
  have hrAt (y : E) (hy : y ∈ U) := (hr y hy).contMDiffAt (hU.mem_nhds hy)
  have hSource : ∀ᶠ y in 𝓝 x, r y ∈ c.source := by
    simp only [c, extChartAt_source]
    exact (hrAt x hxU).continuousAt.eventually ((chartAt D p).open_source.eventually_mem (mem_chart_source D p))
  have hc : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ c (r x) :=
    contMDiffAt_extChartAt (x := p)
  have hCoord := (hc.comp x (hrAt x hxU)).contDiffAt
  have hSurj : Surjective (fderiv ℝ (c ∘ r) x) :=
    fderiv_extChartAt_comp_surjective (hrAt x hxU) hxS hx
  have hEv : ∀ᶠ y in 𝓝 x, Surjective (fderiv ℝ (c ∘ r) y) :=
    (hCoord.continuousAt_fderiv (by simp)).eventually (eventually_surjective_continuousLinearMap hSurj)
  filter_upwards [hSource, hU.eventually_mem hxU, hEv] with y hys hyU hFy
  rw [fderiv_extChartAt_comp_eq (hrAt y hyU) hys] at hFy
  intro v
  obtain ⟨u, hu⟩ := hFy (mvfderiv 𝓘(ℝ, D) c (r y) v)
  exact ⟨u, (isInvertible_mfderiv_extChartAt hys).injective hu⟩

set_option maxHeartbeats 3900000 in
/-- A neighborhood retraction is a submersion after restricting its
domain to a smaller open neighborhood of the retracted image. -/
theorem smooth_retraction_exists_submersion_neighborhood
    {e : M → E} (he : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ e)
    {r : E → M} (hInv : r ∘ e = id) {V : Set E} (hV : IsOpen V) (hImage : range e ⊆ V)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r V) :
    ∃ U : Set E, IsOpen U ∧ range e ⊆ U ∧ U ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r U ∧
      ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r y) := by
  have hOnto (p : M) : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r (e p)) := by
    have hp := hImage (mem_range_self p)
    have hAt := (hr _ hp).contMDiffAt (hV.mem_nhds hp)
    have hh := mfderiv_comp p (hAt.mdifferentiableAt (by simp)) ((he p).mdifferentiableAt (by simp))
    rw [hInv, mfderiv_id] at hh
    intro v
    exact ⟨mfderiv 𝓘(ℝ, D) 𝓘(ℝ, E) e p v, (DFunLike.congr_fun hh v).symm⟩
  let W := {y ∈ V | Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) r y)}
  have hWV : interior W ⊆ V := interior_subset.trans (fun _ hz => hz.1)
  refine ⟨interior W, isOpen_interior, ?_, hWV, hr.mono hWV, fun y hy => (interior_subset hy).2⟩
  rintro _ ⟨p, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  have hp := hImage (mem_range_self p)
  exact (hV.eventually_mem hp).and (eventually_surjective_mfderiv hV hp hr (hOnto p))

set_option maxHeartbeats 4000000 in
/-- The nearest-point retraction can be chosen on a neighborhood
where its derivative is everywhere surjective. -/
theorem compact_immersion_nearestPoint_smooth_submersion_on_neighborhood
    [CompactSpace M] [Nonempty M] [T2Space M]
    (e : C(M, E)) (he : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ e)
    (hInject : Injective e) (hImm : ∀ p, Injective (mvfderiv 𝓘(ℝ, D) e p)) :
    ∃ U : Set E, IsOpen U ∧ range e ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ (compactNearestPoint e) U ∧
      ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) (compactNearestPoint e) y) := by
  obtain ⟨V, hV, hImage, hr⟩ := compact_immersion_nearestPoint_smooth_on_neighborhood e he hInject hImm
  let r := compactNearestPoint e
  have hInv : r ∘ e = id := funext (compactNearestPoint_leftInverse e hInject)
  obtain ⟨U, hU, hRange, _, hSmooth, hSub⟩ :=
    smooth_retraction_exists_submersion_neighborhood he hInv hV hImage hr
  exact ⟨U, hU, hRange, hSmooth, hSub⟩

end

end Uniruledness.AbelianCover
