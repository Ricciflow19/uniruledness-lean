import Uniruledness.AbelianCover.RiemannianCoordinateMetric

/-! Gluing compatible sections of the native tangent metric bundle. -/

namespace Uniruledness.AbelianCover

open Bornology Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {Λ E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) 1 M]

private abbrev T (p : M) := TangentSpace 𝓘(ℝ, E) p
private abbrev MetricForm (p : M) := T (E := E) p →L[ℝ] T (E := E) p →L[ℝ] ℝ
private abbrev ModelForm := E →L[ℝ] E →L[ℝ] ℝ

/-- Compatible smooth metric tensors on the members of an open cover
assemble to a native smooth Riemannian metric. Its tensor agrees on
each member with the given local tensor. -/
theorem exists_contMDiffRiemannianMetric_of_openCover
    (U : Λ → Set M) (hU : ∀ i, IsOpen (U i)) (hCover : ∀ p : M, ∃ i, p ∈ U i)
    {n : ℕ∞ω} (h : Λ → ∀ p : M, MetricForm (E := E) p)
    (hAgree : ∀ i j p, p ∈ U i → p ∈ U j → h i p = h j p)
    (hSymm : ∀ i p, p ∈ U i → ∀ v w, h i p v w = h i p w v)
    (hPos : ∀ i p, p ∈ U i → ∀ v, v ≠ 0 → 0 < h i p v v)
    (hBounded : ∀ i p, p ∈ U i → IsVonNBounded ℝ {v | h i p v v < 1})
    (hSmooth : ∀ i p, p ∈ U i →
      ContMDiffAt 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, ModelForm (E := E))) n
        (fun q => TotalSpace.mk' (ModelForm (E := E)) q (h i q)) p) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (T (E := E) (M := M)),
      ∀ i p, p ∈ U i → g.inner p = h i p := by
  let pick (p : M) := (hCover p).choose
  have hPick (p : M) : p ∈ U (pick p) := (hCover p).choose_spec
  let g (p : M) := h (pick p) p
  have hLocal (i : Λ) (p : M) (hp : p ∈ U i) : g p = h i p :=
    hAgree (pick p) i p (hPick p) hp
  refine ⟨⟨g, fun p => hSymm (pick p) p (hPick p), fun p => hPos (pick p) p (hPick p),
    fun p => hBounded (pick p) p (hPick p), ?_⟩, hLocal⟩
  intro p
  apply (hSmooth (pick p) p (hPick p)).congr_of_eventuallyEq
  filter_upwards [(hU (pick p)).eventually_mem (hPick p)] with q hq
  exact congrArg (TotalSpace.mk' (ModelForm (E := E)) q) (hLocal (pick p) q hq)

end

end Uniruledness.AbelianCover
