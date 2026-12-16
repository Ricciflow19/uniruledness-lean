import Uniruledness.AbelianCover.CompactOrbitChartGluing
import Uniruledness.AbelianCover.SeparableHeightCancellationModel

/-! A separable height formula survives gluing of
compatible orbit coordinates. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V D M J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev I := Model (ℝ × (E × V))

/-- The common chart along a compact orbit segment
inherits a height formula shared by its coordinate patches. -/
theorem exists_glued_separable_morse_tube
    (f : M → ℝ) (h : ℝ → ℝ)
    (T : J → OpenPartialHomeomorph (ℝ × (E × V)) M) (U : J → Set (ℝ × (E × V)))
    (hU : ∀ j, IsOpen (U j)) (hUT : ∀ j, U j ⊆ (T j).source)
    (hT : ∀ j, ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ (T j) (T j).source)
    (hTi : ∀ j, ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ (T j).symm (T j).target)
    (hAgree : ∀ i j, EqOn (T i) (T j) (U i ∩ U j))
    (hProfile : ∀ j z, z ∈ U j → f (T j z) = h z.1 + quadraticMorseFunction z.2)
    {K : Set ℝ} (hK : IsCompact K) (γ : ℝ → M) (hγ : InjOn γ K)
    (hCover : ∀ t ∈ K, ∃ j, (t, (0 : E × V)) ∈ U j)
    (hCenter : ∀ j t, t ∈ K → (t, (0 : E × V)) ∈ U j → T j (t, 0) = γ t) :
    ∃ (r : ℝ) (W : Set ℝ) (S : OpenPartialHomeomorph (ℝ × (E × V)) M),
      0 < r ∧ IsOpen W ∧ K ⊆ W ∧ S.source = W ×ˢ ball 0 r ∧
      ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ S.symm S.target ∧
      (∀ t ∈ K, S (t, 0) = γ t) ∧
      (∀ z ∈ S.source, f (S z) = h z.1 + quadraticMorseFunction z.2) ∧
      ∀ j, EqOn S (T j) (S.source ∩ U j) := by
  obtain ⟨r, W, S, hr, hW, hKW, hSrc, hSU, hS, hSi, hMid, hPatch⟩ :=
    exists_glued_chart_along_compact_orbit T U hU hUT hT hTi hAgree hK γ hγ hCover hCenter
  refine ⟨r, W, S, hr, hW, hKW, hSrc, hS, hSi, hMid, ?_, hPatch⟩
  intro z hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hSU hz)
  exact (congrArg f (hPatch j ⟨hz, hj⟩)).trans (hProfile j z hj)

/-- A squared-norm transverse disk fitting strictly inside
the radius of a product chart is contained in that chart. -/
theorem morse_transverse_disk_subset_product_ball
    {r ρ : ℝ} (hρ : 0 < ρ) (hr : r < ρ ^ 2) :
    {z : E × V | morseTransverseRadiusSq z ≤ r} ⊆ ball (0 : E × V) ρ := by
  intro z hz
  change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ r at hz
  apply mem_ball_zero_iff.mpr
  rw [Prod.norm_def, max_lt_iff]
  constructor <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

end

end Uniruledness.AbelianCover
