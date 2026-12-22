import Uniruledness.AbelianCover.RelativeFramedLinkRepresentative
import Uniruledness.AbelianCover.AmbientDiffeomorphismOfCircleIsotopy

/-! Arbitrary freely homotopic parametrized framed circles are
ambiently equivalent through a third circle disjoint from both. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {M : Type} {r : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r

set_option maxHeartbeats 7500000 in
/-- The ambient alignment of framed cores only requires a free homotopy
of their parametrizations. Any intersections between the original cores
are bypassed using an intermediate disjoint representative. -/
theorem exists_ambientDiffeomorph_of_arbitrary_homotopic_framed_cores
    (hr : 4 < r + 1) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (A B : Framed (M := M) (r := r)) (q : sphere (0 : Euc r) 1)
    (hHom : A.core.Homotopic B.core) :
    ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
      ∀ z : Circle, D (A.core z) = B.core z := by
  let K (i : Bool) := if i then B else A
  let : ChartedSpace (Euc 0) Bool := ChartedSpace.ofDiscreteTopology
  let : IsManifold (𝓡 0) ∞ Bool := IsManifold.of_discreteTopology ∞
  let : ChartedSpace (Euc 0 × Euc 1) (Bool × Circle) := prodChartedSpace (Euc 0) Bool (Euc 1) Circle
  have hModel : J (Euc 0 × Euc 1) = (𝓡 0).prod (𝓡 1) := modelWithCornersSelf_prod
  let : IsManifold (J (Euc 0 × Euc 1)) ∞ (Bool × Circle) := by
    rw [hModel]
    exact IsManifold.prod Bool Circle
  let e : (Euc 0 × Euc 1) ≃L[ℝ] Euc 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euc, finrank_prod])
  let : ChartedSpace (Euc 1) (Bool × Circle) := realLinearChartedSpace e
  let : IsManifold (𝓡 1) ∞ (Bool × Circle) := realLinearChartedSpace_isManifold e
  let k (v : Bool × Circle) := (K v.1).core v.2
  have hCore (i : Bool) : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ (K i).core := by
    have h := (K i).smooth.comp_contMDiff
      (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓡 1) ((𝓡 1).prod (J (Euc r))) ∞
        (fun z : Circle => (z, (0 : Euc r)))) (fun z => by rw [(K i).tube_source]; exact
          ⟨mem_univ _, mem_ball_self (K i).radius_pos⟩)
    exact (funext (K i).tube_core) ▸ h
  have hkProd : ContMDiff (J (Euc 0 × Euc 1)) (J (Euc (r + 1))) ∞ k := by
    rw [hModel]
    intro v
    have hEq : k =ᶠ[𝓝 v] (K v.1).core ∘ Prod.snd := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({v.1} : Set Bool)).mem_nhds (mem_singleton v.1))] with z hz
      change z.1 ∈ ({v.1} : Set Bool) at hz
      simp [k, mem_singleton_iff.mp hz]
    exact ((hCore v.1).comp contMDiff_snd v).congr_of_eventuallyEq hEq
  have hk : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ k :=
    hkProd.comp (contMDiff_id_from_realLinearChartedSpace e)
  let Q := range k
  have hQ : IsClosed Q := (isCompact_range hk.continuous).isClosed
  obtain ⟨C, hAC, hC⟩ := exists_framed_circle_homotopic_avoiding_link hr hOrient A.core hk
    (by simp; omega) hQ Subset.rfl
  have hCcore : range C.core ⊆ Qᶜ := by
    rintro _ ⟨p, rfl⟩
    apply hC
    rw [← C.tube_core]
    exact C.tube.map_source (C.tube_source.symm ▸ ⟨mem_univ _, mem_ball_self C.radius_pos⟩)
  obtain ⟨U, V, hU, hV, hUQ, hVC, hUV⟩ :=
    normal_separation hQ (isCompact_range C.core.continuous).isClosed
      (disjoint_left.mpr fun _ h₁ h₂ => hCcore h₂ h₁)
  have hK (i : Bool) : range (K i).core ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact hUQ ⟨(i, z), rfl⟩
  obtain ⟨A', hA', _, hAT, _⟩ := A.exists_restriction_into_open hU (by simpa [K] using hK false)
  obtain ⟨B', hB', _, hBT, _⟩ := B.exists_restriction_into_open hU (by simpa [K] using hK true)
  obtain ⟨C', hC', _, hCT, _⟩ := C.exists_restriction_into_open hV hVC
  have hAC' : A'.core.Homotopic C'.core := by rw [hA', hC']; exact hAC
  have hCB' : C'.core.Homotopic B'.core := by rw [hB', hC']; exact hAC.symm.trans hHom
  have hq := mem_sphere_zero_iff_norm.mp q.property
  obtain ⟨D₀, hD₀⟩ := exists_ambientDiffeomorph_of_homotopic_framed_cores hr hOrient A' C'
    (hUV.mono (hAT.trans inter_subset_right) (hCT.trans inter_subset_right)) q.val q.val hq hq hAC'
  obtain ⟨D₁, hD₁⟩ := exists_ambientDiffeomorph_of_homotopic_framed_cores hr hOrient C' B'
    (hUV.symm.mono (hCT.trans inter_subset_right) (hBT.trans inter_subset_right)) q.val q.val hq hq hCB'
  refine ⟨D₀.trans D₁, fun z => ?_⟩
  change D₁ (D₀ (A.core z)) = B.core z
  rw [← hA', hD₀, hD₁, hB']

end

end Uniruledness.AbelianCover
