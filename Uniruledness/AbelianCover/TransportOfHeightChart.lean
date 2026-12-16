import Uniruledness.AbelianCover.SmoothHeightTransport

/-! Identify two transverse flow regions by transporting
a height-preserving chart on one reference slice. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace M] [ChartedSpace D M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)

variable {f : M → ℝ} {g : N → ℝ}

/-- The points reached from the reference chart by
transverse transport on both sides of the chart. -/
def heightChartTransportDomain (L : SmoothHeightTransport (D := D) f)
    (R : SmoothHeightTransport (D := E) g) (C : OpenPartialHomeomorph M N) (b : ℝ) : Set M :=
  {x | (x, b) ∈ L.domain ∧ 0 < L.slope x ∧ L.go (x, b) ∈ C.source ∧
    0 < R.slope (C (L.go (x, b))) ∧ (C (L.go (x, b)), f x) ∈ R.domain}

/-- Go to the reference height, apply the given chart, and
return to the original height on the other side. -/
def heightChartTransport (L : SmoothHeightTransport (D := D) f)
    (R : SmoothHeightTransport (D := E) g) (C : OpenPartialHomeomorph M N) (b : ℝ) (x : M) : N :=
  R.go (C (L.go (x, b)), f x)

private theorem heightChartTransport_reverse
    (L : SmoothHeightTransport (D := D) f) (R : SmoothHeightTransport (D := E) g)
    (C : OpenPartialHomeomorph M N) (b : ℝ) (hHeight : ∀ x ∈ C.source, g (C x) = f x)
    {x : M} (hx : x ∈ heightChartTransportDomain L R C b) :
    heightChartTransport L R C b x ∈ heightChartTransportDomain R L C.symm b ∧
      heightChartTransport R L C.symm b (heightChartTransport L R C b x) = x := by
  let u := L.go (x, b)
  let v := C u
  let y := R.go (v, f x)
  have hu : u ∈ C.source := hx.2.2.1
  have hfv : g v = b := (hHeight u hu).trans (L.height_go (x, b) hx.1)
  have hgy : g y = f x := R.height_go _ hx.2.2.2.2
  have hyS : 0 < R.slope y := R.slope_go _ hx.2.2.2.2
  have h₁ := R.reverse _ hx.2.2.2.2 hx.2.2.2.1
  have h₂ := L.reverse _ hx.1 hx.2.1
  change (y, g v) ∈ R.domain ∧ R.go (y, g v) = v at h₁
  change (u, f x) ∈ L.domain ∧ L.go (u, f x) = x at h₂
  rw [hfv] at h₁
  have hv : v ∈ C.target := C.map_source hu
  have hvu : C.symm v = u := C.left_inv hu
  have hS : 0 < L.slope u := L.slope_go _ hx.1
  change y ∈ heightChartTransportDomain R L C.symm b ∧ heightChartTransport R L C.symm b y = x
  refine ⟨⟨h₁.1, hyS, h₁.2.symm ▸ hv, ?_, ?_⟩, ?_⟩
  · rw [h₁.2, hvu]
    exact hS
  · rw [h₁.2, hvu, hgy]
    exact h₂.1
  · change L.go (C.symm (R.go (y, b)), g y) = x
    rw [h₁.2, hvu, hgy]
    exact h₂.2

set_option maxHeartbeats 5000000 in
private theorem heightChartTransport_smooth
    (L : SmoothHeightTransport (D := D) f) (R : SmoothHeightTransport (D := E) g)
    (C : OpenPartialHomeomorph M N) (b : ℝ) (hf : ContMDiff (Model D) (Model ℝ) ∞ f)
    (hC : ContMDiffOn (Model D) (Model E) ∞ C C.source) :
    IsOpen (heightChartTransportDomain L R C b) ∧
      ContMDiffOn (Model D) (Model E) ∞ (heightChartTransport L R C b)
        (heightChartTransportDomain L R C b) := by
  let A := (fun x : M => (x, b)) ⁻¹' L.domain
  have hA : IsOpen A := (continuous_id.prodMk continuous_const).isOpen_preimage _ L.open_domain
  let u (x : M) := L.go (x, b)
  have hu : ContMDiffOn (Model D) (Model D) ∞ u A :=
    L.smooth_go.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hx => hx)
  let B := A ∩ u ⁻¹' C.source
  have hB : IsOpen B := hu.continuousOn.isOpen_inter_preimage hA C.open_source
  let v (x : M) := C (u x)
  have hv : ContMDiffOn (Model D) (Model E) ∞ v B := hC.comp (hu.mono inter_subset_left) inter_subset_right
  have hV : ContinuousOn (R.slope ∘ v) B := R.continuous_slope.comp_continuousOn hv.continuousOn
  have hLx : IsOpen {x : M | 0 < L.slope x} := isOpen_lt continuous_const L.continuous_slope
  have hRx := hV.isOpen_inter_preimage hB (isOpen_Ioi (a := (0 : ℝ)))
  have hP : ContMDiffOn (Model D) ((Model E).prod (Model ℝ)) ∞
      (fun x => (v x, f x)) B := hv.prodMk hf.contMDiffOn
  have hD := hP.continuousOn.isOpen_inter_preimage hB R.open_domain
  constructor
  · convert (hLx.inter hRx).inter hD using 1
    ext x
    simp only [heightChartTransportDomain, mem_ofPred_eq, B, A, u, v, mem_inter_iff, mem_preimage,
      Function.comp_apply, mem_Ioi]
    tauto
  · exact R.smooth_go.comp (hP.mono (fun _ hx => ⟨hx.1, hx.2.2.1⟩)) (fun _ hx => hx.2.2.2.2)

set_option maxHeartbeats 4500000 in
/-- A smooth height-preserving chart extends along both
transverse flows. The resulting chart preserves height
and is inverted by the reverse transport construction. -/
theorem exists_chart_extended_by_height_transport
    (L : SmoothHeightTransport (D := D) f) (R : SmoothHeightTransport (D := E) g)
    (C : OpenPartialHomeomorph M N) (b : ℝ)
    (hf : ContMDiff (Model D) (Model ℝ) ∞ f) (hg : ContMDiff (Model E) (Model ℝ) ∞ g)
    (hC : ContMDiffOn (Model D) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (Model D) ∞ C.symm C.target)
    (hHeight : ∀ x ∈ C.source, g (C x) = f x) :
    ∃ T : OpenPartialHomeomorph M N,
      T.source = heightChartTransportDomain L R C b ∧
      T.target = heightChartTransportDomain R L C.symm b ∧
      (T : M → N) = heightChartTransport L R C b ∧
      ContMDiffOn (Model D) (Model E) ∞ T T.source ∧
      ContMDiffOn (Model E) (Model D) ∞ T.symm T.target ∧
      ∀ x ∈ T.source, g (T x) = f x := by
  have hHeighti (y : N) (hy : y ∈ C.target) : f (C.symm y) = g y := by
    have he := hHeight (C.symm y) (C.map_target hy)
    rwa [C.right_inv hy, eq_comm] at he
  obtain ⟨hU, hT⟩ := heightChartTransport_smooth L R C b hf hC
  obtain ⟨hV, hTi⟩ := heightChartTransport_smooth R L C.symm b hg hCi
  let T : OpenPartialHomeomorph M N :=
    { toFun := heightChartTransport L R C b
      invFun := heightChartTransport R L C.symm b
      source := heightChartTransportDomain L R C b
      target := heightChartTransportDomain R L C.symm b
      map_source' := fun _ hx => (heightChartTransport_reverse L R C b hHeight hx).1
      map_target' := fun _ hy => (heightChartTransport_reverse R L C.symm b hHeighti hy).1
      left_inv' := fun _ hx => (heightChartTransport_reverse L R C b hHeight hx).2
      right_inv' := fun _ hy => (heightChartTransport_reverse R L C.symm b hHeighti hy).2
      open_source := hU
      open_target := hV
      continuousOn_toFun := hT.continuousOn
      continuousOn_invFun := hTi.continuousOn }
  exact ⟨T, rfl, rfl, rfl, hT, hTi, fun _ hx => R.height_go _ hx.2.2.2.2⟩

end

end Uniruledness.AbelianCover
