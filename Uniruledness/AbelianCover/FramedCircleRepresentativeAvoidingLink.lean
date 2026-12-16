import Uniruledness.AbelianCover.RelativeEmbeddingIntoCompactManifold
import Uniruledness.AbelianCover.SphereNormalizationDifferential
import Uniruledness.AbelianCover.FramedTubeOfOrientedEmbeddedCircle
import Uniruledness.AbelianCover.DisjointFramedCircleTubes
import Uniruledness.AbelianCover.FundamentalGroupCircleRepresentative
import Uniruledness.AbelianCover.TransportedLoopNormalClosure

/-! A circle class on a compact regular level can be represented
by a framed embedding disjoint from a fixed attaching link. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology Path.Homotopic.Quotient
open scoped ContDiff Manifold

noncomputable section

local instance framedCircleRepresentativeAvoidingLinkDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {D F M Y : Type}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold (J D) ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold (J F) ∞ M] [T2Space M] [CompactSpace M]

set_option maxHeartbeats 6300000 in
/-- Approximate a continuous circle in its free homotopy class by
a smooth embedded circle avoiding a prescribed smooth obstacle. -/
theorem exists_smooth_embedded_circle_homotopic_avoiding
    (f : C(Circle, M)) {k : Y → M} (hk : ContMDiff (J D) (J F) ∞ k)
    (hDim : 4 < finrank ℝ F) (hObsDim : 2 + finrank ℝ D < finrank ℝ F) :
    ∃ g : C(Circle, M), f.Homotopic g ∧ ContMDiff (𝓡 1) (J F) ∞ g ∧
      IsClosedEmbedding g ∧ (∀ z, Injective (mfderiv (𝓡 1) (J F) g z)) ∧
      Disjoint (range g) (range k) := by
  let : Nonempty M := ⟨f 1⟩
  let U := ({0} : Set ℂ)ᶜ
  let K := {z : ℂ | ‖z‖ ∈ Icc (1 / 2 : ℝ) 2}
  let f₀ := f ∘ sphereNormalize (1 : Circle)
  have hU : IsOpen U := isOpen_compl_singleton
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro z hz
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using hz.2)
  have hKU : K ⊆ U := fun z hz =>
    norm_ne_zero_iff.mp ((by norm_num : 0 < (1 : ℝ) / 2).trans_le hz.1).ne'
  have hIn (z : Circle) : z.val ∈ K := by
    change ‖z.val‖ ∈ Icc (1 / 2 : ℝ) 2
    rw [mem_sphere_zero_iff_norm.mp z.property]
    norm_num [mem_Icc]
  have hNear (z : Circle) : K ∈ 𝓝 z.val := by
    have hO : IsOpen {w : ℂ | ‖w‖ ∈ Ioo (1 / 2 : ℝ) 2} := isOpen_Ioo.preimage continuous_norm
    have hz : z.val ∈ {w : ℂ | ‖w‖ ∈ Ioo (1 / 2 : ℝ) 2} := by
      change ‖z.val‖ ∈ Ioo (1 / 2 : ℝ) 2
      rw [mem_sphere_zero_iff_norm.mp z.property]
      norm_num [mem_Ioo]
    exact Filter.mem_of_superset (hO.mem_nhds hz) (fun _ h => Ioo_subset_Icc_self h)
  have hf₀ : ContinuousOn f₀ U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.comp
      (sphereNormalize_continuous_comp (1 : Circle) continuous_subtype_val (fun x : U => x.property))
  obtain ⟨g₀, hg₀, hEmb, hImm, hAvoid, hHom⟩ :=
    exists_relative_immersed_embedding_in_local_coordinate_domain f₀ hU hf₀ hK hKU
      isClosed_empty (empty_subset K) isOpen_empty (empty_subset (∅ : Set ℂ)) contMDiffOn_empty
      hk (by simpa [Complex.finrank_real_complex] using hDim)
      (by rwa [Complex.finrank_real_complex]) (fun _ hy => hy.elim) (fun _ hy => hy.elim)
  let j : C(Circle, K) := ⟨fun z => ⟨z.val, hIn z⟩, continuous_subtype_val.subtype_mk _⟩
  have hJEmb : IsClosedEmbedding j :=
    j.continuous.isClosedEmbedding (fun _ _ he => Subtype.ext (congrArg (Subtype.val : K → ℂ) he))
  let g : C(Circle, M) := ⟨fun z => g₀ z.val, hg₀.continuousOn.comp_continuous continuous_subtype_val hIn⟩
  obtain ⟨H⟩ := hHom
  have hG : ContMDiff (𝓡 1) (J F) ∞ g := hg₀.comp_contMDiff contMDiff_coe_sphere hIn
  have hFg : f.Homotopic g := ⟨{
    toFun := fun z => H (z.1, j z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))
    map_zero_left := fun z => (H.apply_zero (j z)).trans (congrArg f (sphereNormalize_of_mem _ z))
    map_one_left := fun z => H.apply_one (j z) }⟩
  refine ⟨g, hFg, hG, hEmb.comp hJEmb, ?_, ?_⟩
  · intro z
    let val : Circle → ℂ := Subtype.val
    have hVal : ContMDiff (𝓡 1) (J ℂ) ∞ val := contMDiff_coe_sphere (E := ℂ) (n := 1)
    have hJ : Injective (mfderiv (𝓡 1) (J ℂ) val z) := by
      have h := sphereTangentRetraction_comp_inclusion (m := 1) (1 : Circle) z
      exact (show LeftInverse (sphereTangentRetraction (m := 1) (1 : Circle) z)
        (mfderiv (𝓡 1) (J ℂ) val z) from fun w => DFunLike.congr_fun h w).injective
    have hDerivative : MDifferentiableAt (J ℂ) (J F) g₀ z.val := by
      exact (hg₀.contMDiffAt (hNear z)).mdifferentiableAt (by simp)
    change Injective (mfderiv (𝓡 1) (J F) (g₀ ∘ val) z)
    rw [mfderiv_comp z hDerivative ((hVal z).mdifferentiableAt (by simp))]
    exact (hImm z.val (hIn z)).comp hJ
  · rw [sdiff_empty] at hAvoid
    exact hAvoid.mono_left (by rintro _ ⟨z, rfl⟩; exact ⟨z.val, hIn z, rfl⟩)

section Framing

variable {X : Type} {r : ℕ} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Euc (r + 1)) X] [IsManifold (J (Euc (r + 1))) ∞ X]

set_option maxHeartbeats 6200000 in
/-- A circle class has a framed representative whose entire tube
misses the prescribed closed link obstacle. -/
theorem exists_framed_circle_homotopic_avoiding_link
    (hr : 4 < r + 1) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) X)
    (f : C(Circle, X)) {k : Y → X} (hk : ContMDiff (J D) (J (Euc (r + 1))) ∞ k)
    (hObsDim : 2 + finrank ℝ D < r + 1)
    {Q : Set X} (hQ : IsClosed Q) (hSub : Q ⊆ range k) :
    ∃ A : FramedInteriorCircleTube (J (Euc (r + 1))) X r, f.Homotopic A.core ∧ A.tube.target ⊆ Qᶜ := by
  obtain ⟨g, hHom, hg, hEmb, hImm, hAvoid⟩ :=
    exists_smooth_embedded_circle_homotopic_avoiding f hk (by simpa [Euc] using hr)
      (by simpa [Euc] using hObsDim)
  have hInside (z : Circle) : g z ∈ (J (Euc (r + 1))).interior X := by
    change extChartAt (J (Euc (r + 1))) (g z) (g z) ∈ _root_.interior (range (J (Euc (r + 1))))
    rw [ModelWithCorners.range_eq_univ, interior_univ]
    exact mem_univ _
  obtain ⟨R, hR, T, hSrc, hCore, hInt, hT, hTi⟩ :=
    exists_framed_tube_of_oriented_embedded_circle (by omega) (J (Euc (r + 1))) hOrient
      g hg hEmb.injective hImm hInside
  obtain ⟨δ, hδ, hδR, T', hSrc', hAway, hTT, hForward, hInverse⟩ :=
    exists_tube_restriction_into_open T hR hSrc hQ.isOpen_compl
      (fun z => (hCore z).symm ▸ fun hz => Set.disjoint_left.mp hAvoid (mem_range_self z) (hSub hz))
  have hSubSrc : T'.source ⊆ T.source := by
    rw [hSrc', hSrc]
    exact prod_mono_right (ball_subset_ball hδR.le)
  let A : FramedInteriorCircleTube (J (Euc (r + 1))) X r :=
    { core := g, radius := δ, radius_pos := hδ, tube := T', tube_source := hSrc',
      tube_core := fun z => (congrFun hForward (z, 0)).trans (hCore z),
      interior := hTT.trans hInt, smooth := hForward.symm ▸ hT.mono hSubSrc,
      inv_smooth := hInverse.symm ▸ hTi.mono hTT }
  exact ⟨A, hHom, hAway⟩

/-- The new framing represents the specified based class after
extending its reference path along the free homotopy. -/
theorem exists_framed_circle_representing_class_avoiding_link
    (hr : 4 < r + 1) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) X)
    (x : X) (w : FundamentalGroup X x)
    {k : Y → X} (hk : ContMDiff (J D) (J (Euc (r + 1))) ∞ k)
    (hObsDim : 2 + finrank ℝ D < r + 1)
    {Q : Set X} (hQ : IsClosed Q) (hSub : Q ⊆ range k) :
    ∃ A : FramedInteriorCircleTube (J (Euc (r + 1))) X r, A.tube.target ⊆ Qᶜ ∧
      ∃ s : Path x (A.core 1), transportedLoop s (fundamentalCircleLoop.map A.core.continuous) = w := by
  obtain ⟨f, hf, hw⟩ := exists_circle_map_representing_fundamentalGroup x w
  obtain ⟨A, ⟨H⟩, hAvoid⟩ := exists_framed_circle_homotopic_avoiding_link hr hOrient f hk hObsDim hQ hSub
  let p := (Path.refl x).cast rfl hf
  refine ⟨A, hAvoid, p.trans (H.evalAt 1), ?_⟩
  rw [transportedLoop_eq_of_free_homotopy H 1 fundamentalCircleLoop p, transportedLoop_cast_refl hf]
  rw [FundamentalGroup.mapOfEq_apply] at hw
  rw [← mk_map, ← mk_cast] at hw
  exact hw

end Framing

end

end Uniruledness.AbelianCover
