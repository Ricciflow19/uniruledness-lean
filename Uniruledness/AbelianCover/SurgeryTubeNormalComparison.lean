import Uniruledness.AbelianCover.FramedSphereFromTube
import Uniruledness.AbelianCover.FramedSphereSurgeryPSC

/-! The PSC surgery construction in a geodesic tube aligned to a given tube. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {I J E V M : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Coord (I : Type u) (n : ℕ) := I ⊕ Fin n → ℝ
private abbrev Model (I : Type u) (n : ℕ) [Fintype I] := 𝓘(ℝ, Coord I n)
private abbrev TubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (𝓡 m).prod (𝓘(ℝ, V))

set_option maxHeartbeats 4700000 in
/-- A smooth framed tube containing its zero section agrees on a small disk
with a normal exponential tube, after an ambient diffeomorphism. The normal
exponential surgery can be carried out within that disk. -/
theorem exists_surgeryPSC_alignedToTube_withRadius
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (G : ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := M) (Model I n)))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model I n) ∞ T T.source)
    (hTi : ContMDiffOn (Model I n) (TubeModel m V) ∞ T.symm T.target)
    (hZero : ∀ p : Sphere E, (p, 0) ∈ T.source)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y)
    (b : (J → ℝ) ≃L[ℝ] V) (hb : ∀ x y, ⟪b x, b y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V) :
    ∃ (r : ℝ) (tube : OpenPartialHomeomorph (Sphere E × V) M)
      (D : M ≃ₘ^∞⟮Model I n, Model I n⟯ M),
      0 < r ∧ tube.source = univ ×ˢ ball (0 : V) r ∧
      (∀ p v, ‖v‖ ≤ r → (p, v) ∈ T.source ∧ D (tube (p, v)) = T (p, v)) ∧
      ContMDiffOn (TubeModel m V) (Model I n) ∞ tube tube.source ∧
      ContMDiffOn (Model I n) (TubeModel m V) ∞ tube.symm tube.target ∧
      HasFramedSurgeryPSCMetricWithRadius (n := n) eDisk tube := by
  let S := FramedSphereNormalEmbedding.ofTube G T hT hTi hZero b hb
  have hI : Fintype.card I = m + 1 := by
    rw [← Module.finrank_fintype_fun_eq_card ℝ, eDisk.toLinearEquiv.finrank_eq]
    exact Fact.out
  have hV : Module.finrank ℝ V = n + 1 := Fact.out
  have hRank : m + Module.finrank ℝ V = Fintype.card (I ⊕ Fin n) := by
    simp only [hV, Fintype.card_sum, Fintype.card_fin, hI]
    omega
  obtain ⟨R, hR, tube, hSrc, hSection, hTube, hTubeInv, hExp⟩ := S.exists_normalTube p₀ hRank
  have hTubeZero (p : Sphere E) : (p, (0 : V)) ∈ tube.source := by
    rw [hSrc]
    exact ⟨mem_univ _, mem_ball_self hR⟩
  obtain ⟨d, hd, D, hD⟩ := exists_ambientDiffeomorph_align_nativeFrameTube G T tube hT hTi hTube hTubeInv
    hZero hTubeZero (fun p => (hSection p).symm) p₀ b
    (S.normal_mfderiv_of_tubeEndpoints tube hSection hTube hR hSrc hExp)
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hS : (univ : Set (Sphere E)) ×ˢ ({0} : Set V) ⊆ T.source := by
    rintro ⟨p, v⟩ ⟨_, hv⟩
    change v ∈ ({0} : Set V) at hv
    simpa only [mem_singleton_iff.mp hv] using hZero p
  obtain ⟨U, B, _, hB, hU, h₀B, hUB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton T.open_source hS
  obtain ⟨s, hs, hBall⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀B (mem_singleton (0 : V))))
  let r := min d (min (R / 2) (s / 2))
  have hr : 0 < r := lt_min hd (lt_min (half_pos hR) (half_pos hs))
  have hrR : r < R :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR)
  have hrs : r < s :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs)
  let A : Set (Sphere E × V) := univ ×ˢ ball (0 : V) r
  let tube' := tube.restrOpen A (isOpen_univ.prod isOpen_ball)
  have hSub : A ⊆ tube.source := by
    rw [hSrc]
    exact prod_mono subset_rfl (ball_subset_ball hrR.le)
  have hSrc' : tube'.source = A := inter_eq_right.mpr hSub
  have hTube' : ContMDiffOn (TubeModel m V) (Model I n) ∞ tube' tube'.source :=
    hTube.mono inter_subset_left
  have hTubeInv' : ContMDiffOn (Model I n) (TubeModel m V) ∞ tube'.symm tube'.target :=
    hTubeInv.mono inter_subset_left
  refine ⟨r, tube', D, hr, hSrc', ?_, hTube', hTubeInv', ?_⟩
  · intro p v hv
    exact ⟨hUB ⟨hU (mem_univ _), hBall (mem_ball_zero_iff.mpr (hv.trans_lt hrs))⟩,
      hD p v (hv.trans (min_le_left _ _))⟩
  · exact S.surgeryPSC_of_tubeEndpoints_withRadius tube' hSection hTube' hTubeInv' hr hSrc' hExp hG eDisk hDisk hn p₀ q₀

/-- A PSC surgery in a normal tube aligned to the given framed tube. -/
theorem exists_surgeryPSC_alignedToTube
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (G : ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := M) (Model I n)))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model I n) ∞ T T.source)
    (hTi : ContMDiffOn (Model I n) (TubeModel m V) ∞ T.symm T.target)
    (hZero : ∀ p : Sphere E, (p, 0) ∈ T.source)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y)
    (b : (J → ℝ) ≃L[ℝ] V) (hb : ∀ x y, ⟪b x, b y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V) :
    ∃ (r : ℝ) (tube : OpenPartialHomeomorph (Sphere E × V) M)
      (D : M ≃ₘ^∞⟮Model I n, Model I n⟯ M),
      0 < r ∧ tube.source = univ ×ˢ ball (0 : V) r ∧
      (∀ p v, ‖v‖ ≤ r → (p, v) ∈ T.source ∧ D (tube (p, v)) = T (p, v)) ∧
      ContMDiffOn (TubeModel m V) (Model I n) ∞ tube tube.source ∧
      ContMDiffOn (Model I n) (TubeModel m V) ∞ tube.symm tube.target ∧
      HasFramedSurgeryPSCMetric (n := n) eDisk tube := by
  obtain ⟨r, tube, D, hr, hSrc, hD, hSm, hInv, hPSC⟩ :=
    exists_surgeryPSC_alignedToTube_withRadius G T hT hTi hZero hG eDisk hDisk b hb hn p₀ q₀
  exact ⟨r, tube, D, hr, hSrc, hD, hSm, hInv, hPSC.toSurgeryPSCMetric⟩

end

end Uniruledness.AbelianCover
