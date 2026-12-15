import Uniruledness.AbelianCover.ContinuousOrthonormalProjectionFrames
import Mathlib.Topology.Homotopy.Basic

/-! A homotopy of maps transports a frame in a projected bundle,
keeping the frame fixed where the maps are stationary. -/

namespace Uniruledness.AbelianCover

open Function Module Set

noncomputable section

variable {Y M F ι : Type*}
  [PseudoMetricSpace Y] [CompactSpace Y] [TopologicalSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

/-- A relative homotopy induces a frame for the final pullback of a
fixed-rank projected bundle. -/
theorem continuous_projectionFrame_transport_of_homotopyRel
    {f g : C(Y, M)} {S : Set Y} (H : f.HomotopyRel g S)
    (P : C(M, F →L[ℝ] F)) (hP : ∀ y v, P y (P y v) = P y v)
    (hRank : ∀ y, finrank ℝ (P y).range = Fintype.card ι)
    (b : C(Y, ι → F)) (hB : ∀ y, Orthonormal ℝ (b y))
    (hFix : ∀ y i, P (f y) (b y i) = b y i) :
    ∃ c : C(Y, ι → F), EqOn c b S ∧ (∀ y, Orthonormal ℝ (c y)) ∧
      ∀ y, Submodule.span ℝ (range (c y)) = (P (g y)).range := by
  classical
  let A := P.comp H.toContinuousMap
  obtain ⟨B, hOrtho, hFixed, _, hStationary⟩ :=
    continuous_orthonormal_frame_transport_of_projection_homotopy A
      (fun z v => hP (H z) v) b hB (fun y i => by
        change P (H (0, y)) (b y i) = b y i
        rw [H.apply_zero]
        exact hFix y i)
  let c := B.comp ⟨fun y => (1, y), continuous_const.prodMk continuous_id⟩
  refine ⟨c, ?_, fun y => hOrtho (1, y), ?_⟩
  · intro y hy
    change B (1, y) = b y
    apply hStationary y _ 1
    intro t
    change P (H (t, y)) = P (H (0, y))
    rw [H.eq_fst t hy, H.apply_zero]
  · intro y
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have h := hFixed (1, y) i
      change P (H (1, y)) (c y i) = c y i at h
      rw [H.apply_one] at h
      exact ⟨c y i, h⟩
    · change finrank ℝ (P (g y)).range ≤ finrank ℝ (Submodule.span ℝ (range (B (1, y))))
      rw [finrank_span_eq_card (hOrtho (1, y)).linearIndependent, hRank]

end

end Uniruledness.AbelianCover
