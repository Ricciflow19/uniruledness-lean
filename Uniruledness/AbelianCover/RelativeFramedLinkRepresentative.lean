import Uniruledness.AbelianCover.FramedCircleRepresentativeAvoidingLink
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! Select a prescribed relator in the complement of finitely many
framed circles, then shrink the old tubes without altering their germs. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {M : Type} {r : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r

omit [T2Space M] [CompactSpace M] [IsManifold (J (Euc (r + 1))) ∞ M] in
/-- A restriction into a neighborhood of the core retains both
the circle parametrization and the entire framed germ. -/
theorem FramedInteriorCircleTube.exists_restriction_into_open
    (A : Framed (M := M) (r := r)) {U : Set M} (hU : IsOpen U)
    (hCore : range A.core ⊆ U) :
    ∃ A' : Framed (M := M) (r := r), A'.core = A.core ∧ A'.radius < A.radius ∧
      A'.tube.target ⊆ A.tube.target ∩ U ∧ (A'.tube : Circle × Euc r → M) = A.tube := by
  obtain ⟨δ, hδ, hδR, T, hSrc, hAway, hTT, hForward, hInverse⟩ :=
    exists_tube_restriction_into_open A.tube A.radius_pos A.tube_source hU
      (fun z => (A.tube_core z).symm ▸ hCore (mem_range_self z))
  have hSubSrc : T.source ⊆ A.tube.source := by
    rw [hSrc, A.tube_source]
    exact prod_mono_right (ball_subset_ball hδR.le)
  let A' : Framed (M := M) (r := r) :=
    { core := A.core, radius := δ, radius_pos := hδ, tube := T, tube_source := hSrc,
      tube_core := fun z => (congrFun hForward (z, 0)).trans (A.tube_core z),
      interior := hTT.trans A.interior, smooth := hForward.symm ▸ A.smooth.mono hSubSrc,
      inv_smooth := hInverse.symm ▸ A.inv_smooth.mono hTT }
  exact ⟨A', rfl, hδR, subset_inter hTT hAway, hForward⟩

set_option maxHeartbeats 7200000 in
/-- A prescribed based class has a framed representative disjoint from
the original link after restricting each original framing to a smaller tube. -/
theorem exists_framed_circle_representing_class_avoiding_finite_link
    {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (hr : 4 < r + 1) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (x : M) (w : FundamentalGroup M x)
    (A : ι → Framed (M := M) (r := r))
    (hDisj : Pairwise fun i j => Disjoint (A i).tube.target (A j).tube.target) :
    ∃ B : Framed (M := M) (r := r),
      ∃ s : Path x (B.core 1), transportedLoop s (fundamentalCircleLoop.map B.core.continuous) = w ∧
      ∃ A' : ι → Framed (M := M) (r := r),
        (∀ i, (A' i).core = (A i).core ∧ (A' i).radius < (A i).radius ∧
          (A' i).tube.target ⊆ (A i).tube.target ∧
          ((A' i).tube : Circle × Euc r → M) = (A i).tube) ∧
        Pairwise (fun i j => Disjoint (A' i).tube.target (A' j).tube.target) ∧
        ∀ i, Disjoint B.tube.target (A' i).tube.target := by
  classical
  let : MetricSpace ι := TopologicalSpace.metrizableSpaceMetric ι
  let : ChartedSpace (Euc 0) ι := ChartedSpace.ofDiscreteTopology
  let : IsManifold (𝓡 0) ∞ ι := IsManifold.of_discreteTopology ∞
  let : ChartedSpace (Euc 0 × Euc 1) (ι × Circle) := prodChartedSpace (Euc 0) ι (Euc 1) Circle
  have hModel : J (Euc 0 × Euc 1) = (𝓡 0).prod (𝓡 1) := modelWithCornersSelf_prod
  let : IsManifold (J (Euc 0 × Euc 1)) ∞ (ι × Circle) := by
    rw [hModel]
    exact IsManifold.prod ι Circle
  let e : (Euc 0 × Euc 1) ≃L[ℝ] Euc 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euc, finrank_prod])
  let : ChartedSpace (Euc 1) (ι × Circle) := realLinearChartedSpace e
  let : IsManifold (𝓡 1) ∞ (ι × Circle) := realLinearChartedSpace_isManifold e
  let k (v : ι × Circle) := (A v.1).core v.2
  have hCore (i : ι) : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ (A i).core := by
    have h := (A i).smooth.comp_contMDiff
      (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓡 1) ((𝓡 1).prod (J (Euc r))) ∞
        (fun z : Circle => (z, (0 : Euc r)))) (fun z => by rw [(A i).tube_source]; exact
          ⟨mem_univ _, mem_ball_self (A i).radius_pos⟩)
    exact (funext (A i).tube_core) ▸ h
  have hkProd : ContMDiff (J (Euc 0 × Euc 1)) (J (Euc (r + 1))) ∞ k := by
    rw [hModel]
    intro v
    have hEq : k =ᶠ[𝓝 v] (A v.1).core ∘ Prod.snd := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({v.1} : Set ι)).mem_nhds (mem_singleton v.1))] with z hz
      change z.1 ∈ ({v.1} : Set ι) at hz
      simp [k, mem_singleton_iff.mp hz]
    exact ((hCore v.1).comp contMDiff_snd v).congr_of_eventuallyEq hEq
  have hk : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ k :=
    hkProd.comp (contMDiff_id_from_realLinearChartedSpace e)
  let Q := range k
  have hQ : IsClosed Q := (isCompact_range hk.continuous).isClosed
  obtain ⟨B₀, hB₀, s, hs⟩ := exists_framed_circle_representing_class_avoiding_link hr hOrient x w
    hk (by simp; omega) hQ (Subset.rfl)
  have hBCore : range B₀.core ⊆ Qᶜ := by
    rintro _ ⟨z, rfl⟩
    apply hB₀
    rw [← B₀.tube_core z]
    apply B₀.tube.map_source
    rw [B₀.tube_source]
    exact ⟨mem_univ _, mem_ball_self B₀.radius_pos⟩
  obtain ⟨U, V, hU, hV, hUQ, hVB, hUV⟩ :=
    normal_separation hQ (isCompact_range B₀.core.continuous).isClosed
      (Set.disjoint_left.mpr fun _ hz hB => hBCore hB hz)
  obtain ⟨B, hB, _, hBV, _⟩ := B₀.exists_restriction_into_open hV hVB
  have hClass (g : C(Circle, M)) (he : g = B₀.core) :
      ∃ p : Path x (g 1), transportedLoop p (fundamentalCircleLoop.map g.continuous) = w := by
    subst g
    exact ⟨s, hs⟩
  obtain ⟨p, hp⟩ := hClass B.core hB
  have hA (i : ι) : range (A i).core ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact hUQ ⟨(i, z), rfl⟩
  choose A' hA' hRadius hSub hGerm using fun i => (A i).exists_restriction_into_open hU (hA i)
  have hSub₀ (i : ι) : (A' i).tube.target ⊆ (A i).tube.target := (hSub i).trans inter_subset_left
  exact ⟨B, p, hp, A', fun i => ⟨hA' i, hRadius i, hSub₀ i, hGerm i⟩,
    fun i j hij => (hDisj hij).mono (hSub₀ i) (hSub₀ j),
    fun i => hUV.symm.mono (hBV.trans inter_subset_right) ((hSub i).trans inter_subset_right)⟩

end

end Uniruledness.AbelianCover
