import Uniruledness.AbelianCover.FramedBandEndCollars
import Uniruledness.AbelianCover.DisjointFramedCircleTubes
import Uniruledness.AbelianCover.DisjointFramedTubeExteriorPaths
import Uniruledness.AbelianCover.FramedSurgeryRadialCutoff
import Uniruledness.AbelianCover.BandPathGeometry

/-! Construct a slide band along a chosen connector class
between two members of a finite framed attaching link. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

local instance bandBetweenFramedCirclesDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

variable {ι M : Type} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {r : ℕ} [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r

/-- The endpoint of a radial collar at longitudinal coordinate one third. -/
def framedBandConnectorEndpoint (F : Framed (M := M) (r := r)) (z : Circle) (n : Euc r) : M :=
  F.tube (z, (F.radius / 12) • n)

omit [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι] [CompactSpace M] [T2Space M]
  [IsManifold (J (Euc (r + 1))) ∞ M] in
private theorem framedBand_tube_point_avoids_cores
    (F : ι → Framed (M := M) (r := r))
    (hDisj : Pairwise fun i j => Disjoint (F i).tube.target (F j).tube.target)
    (i : ι) (z : Circle) (v : Euc r) (hv : ‖v‖ < (F i).radius) (hv₀ : v ≠ 0) :
    (F i).tube (z, v) ∉ ⋃ j, range (F j).core := by
  have hs : (z, v) ∈ (F i).tube.source := by
    rw [(F i).tube_source]
    exact ⟨mem_univ _, by simpa only [mem_ball, dist_zero_right] using hv⟩
  rintro hm
  obtain ⟨j, w, he⟩ := Set.mem_iUnion.mp hm
  have hw : (w, (0 : Euc r)) ∈ (F j).tube.source := by
    rw [(F j).tube_source]
    exact ⟨mem_univ _, mem_ball_self (F j).radius_pos⟩
  have hEq : (F j).tube (w, 0) = (F i).tube (z, v) := ((F j).tube_core w).trans he
  by_cases hij : i = j
  · subst j
    exact hv₀ (congrArg Prod.snd ((F i).tube.injOn hw hs hEq)).symm
  · exact Set.disjoint_left.mp (hDisj hij) ((F i).tube.map_source hs)
      (hEq ▸ (F j).tube.map_source hw)

set_option maxHeartbeats 13500000 in
/-- A chosen ambient connector class gives an embedded band meeting
the framed link only on its two prescribed attaching arcs. Its
middle strip follows a representative in the common exterior,
and the approximation is relative to both end collars. -/
theorem exists_embedded_band_between_framed_circles
    (hr : 4 < r + 1)
    (F : ι → Framed (M := M) (r := r))
    (hDisj : Pairwise fun i j => Disjoint (F i).tube.target (F j).tube.target)
    {i j : ι} (hij : i ≠ j)
    (n₁ n₂ : Euc r) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (α β : ℝ → Circle) (hα : ContMDiff (J ℝ) (𝓡 1) ∞ α) (hβ : ContMDiff (J ℝ) (𝓡 1) ∞ β)
    (hαInj : InjOn α (Icc (-1) 1)) (hβInj : InjOn β (Icc (-1) 1))
    (hαImm : ∀ u ∈ Icc (-1) 1, Injective (mfderiv (J ℝ) (𝓡 1) α u))
    (hβImm : ∀ u ∈ Icc (-1) 1, Injective (mfderiv (J ℝ) (𝓡 1) β u))
    (p : Path (framedBandConnectorEndpoint (F i) (α 0) n₁)
      (framedBandConnectorEndpoint (F j) (β 0) n₂)) :
    let K := bandRectangle 0 1
    let L := bandRectangle 0 (1 / 8)
    let R := bandRectangle (7 / 8) 1
    ∃ q : Path (framedBandConnectorEndpoint (F i) (α 0) n₁)
        (framedBandConnectorEndpoint (F j) (β 0) n₂), p.Homotopic q ∧
      ∃ f : C(BandPlane, M), ∃ g : BandPlane → M, ∃ hg : ContMDiffOn (J BandPlane) (J (Euc (r + 1))) ∞ g K,
      (∀ z, (bandCoordinates z).1 ∈ Icc (1 / 3) (2 / 3) →
        f z = q (projIcc 0 1 zero_le_one (3 * (bandCoordinates z).1 - 1))) ∧
      IsClosedEmbedding (fun z : K => g z.val) ∧
      (∀ z ∈ K, Injective (mfderiv (J BandPlane) (J (Euc (r + 1))) g z)) ∧
      (∀ z ∈ L, g z = (F i).tube (α (bandCoordinates z).2, (((F i).radius / 4) * (bandCoordinates z).1) • n₁)) ∧
      (∀ z ∈ R, g z = (F j).tube (β (bandCoordinates z).2, (((F j).radius / 4) * (1 - (bandCoordinates z).1)) • n₂)) ∧
      (∀ z ∈ K, 0 < (bandCoordinates z).1 → (bandCoordinates z).1 < 1 → g z ∉ ⋃ l, range (F l).core) ∧
      (f.comp (ContinuousMap.subtypeVal K)).HomotopicRel
        ⟨fun z => g z.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' (L ∪ R)) := by
  classical
  intro K L R
  let a (l : ι) := (F l).radius / 16
  let b (l : ι) := (F l).radius / 8
  let δ (l : ι) := (F l).radius / 4
  have hA (l : ι) : 0 < a l := div_pos (F l).radius_pos (by norm_num)
  have hAB (l : ι) : a l < b l := by dsimp [a, b]; linarith [(F l).radius_pos]
  have hBR (l : ι) : b l < (F l).radius := by dsimp [b]; linarith [(F l).radius_pos]
  have hδ (l : ι) : 0 < δ l := div_pos (F l).radius_pos (by norm_num)
  have hδR (l : ι) : 3 * δ l < (F l).radius := by dsimp [δ]; linarith [(F l).radius_pos]
  choose ρ hρ hRadius hBelow using fun l => exists_framedTube_radial_cutoff (F l).tube
    (F l).tube_source (hBR l)
  have hBelow' (l : ι) : ρ l ⁻¹' Iio (b l) = (F l).tube '' (univ ×ˢ ball (0 : Euc r) (b l)) :=
    hBelow l _ le_rfl
  have hBelowT (l : ι) : ρ l ⁻¹' Iio (b l) ⊆ (F l).tube.target := by
    rw [hBelow']
    apply image_subset_iff.mpr
    intro z hz
    apply (F l).tube.map_source
    rw [(F l).tube_source]
    exact ⟨hz.1, ball_subset_ball (hBR l).le hz.2⟩
  have hExt (l k : ι) (u : Circle) (n : Euc r) (hn : ‖n‖ = 1) :
      a k < ρ k (framedBandConnectorEndpoint (F l) u n) := by
    let v := ((F l).radius / 12) • n
    have hv : ‖v‖ = (F l).radius / 12 := by
      rw [show ‖v‖ = ‖((F l).radius / 12) • n‖ from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (F l).radius_pos (by norm_num)), hn, mul_one]
    by_cases hlk : l = k
    · subst k
      change a l < ρ l ((F l).tube (u, v))
      rw [hRadius l _ _ (by rw [hv]; dsimp [b]; linarith [(F l).radius_pos]), hv]
      dsimp [a]
      linarith [(F l).radius_pos]
    · have hS : (u, v) ∈ (F l).tube.source := by
        rw [(F l).tube_source]
        refine ⟨mem_univ _, ?_⟩
        rw [mem_ball, dist_zero_right, hv]
        linarith [(F l).radius_pos]
      apply (hAB k).trans_le
      exact not_lt.mp fun h => Set.disjoint_left.mp (hDisj hlk) ((F l).tube.map_source hS)
        (hBelowT k h)
  have hD : 1 < finrank ℝ (Euc r) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨q, H, hQ, _⟩ := disjoint_framed_tubes_path_homotopy_to_exterior Finset.univ
    (fun l => (F l).tube) a b (fun l => (F l).radius) ρ (fun l _ => hA l) (fun l _ => hAB l)
    (fun l _ => hBR l) (fun l _ => (F l).tube_source) (fun l _ => hρ l) (fun l _ => hRadius l)
    (fun l _ => hBelow' l) (fun l _ k _ hlk => (hDisj hlk).mono (hBelowT l) (hBelowT k))
    hD p (fun k _ => hExt i k (α 0) n₁ hn₁) (fun k _ => hExt j k (β 0) n₂ hn₂)
  let W := ⋂ l, {x | a l < ρ l x}
  have hW : IsOpen W := isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (hρ l)
  have hQW (s : I) : q s ∈ W := mem_iInter.mpr fun l => hQ l (Finset.mem_univ l) s
  obtain ⟨ℓ, hℓ, hℓT, hℓInj, hℓImm, hℓEq⟩ := exists_smooth_framed_band_end_collar
    (F i).tube (hδ i) (hδR i) (F i).tube_source (F i).smooth (F i).inv_smooth
    n₁ hn₁ 0 1 one_ne_zero α hα hαInj hαImm
  obtain ⟨u, hu, huT, huInj, huImm, huEq⟩ := exists_smooth_framed_band_end_collar
    (F j).tube (hδ j) (hδR j) (F j).tube_source (F j).smooth (F j).inv_smooth
    n₂ hn₂ 1 (-1) (by norm_num) β hβ hβInj hβImm
  have hLSub (v : BandPlane) (hv : v ∈ L) : (bandCoordinates v).1 ∈ Icc (-1) 1 ∧
      (bandCoordinates v).2 ∈ Icc (-1) 1 :=
    ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, hv.2⟩
  have hRSub (v : BandPlane) (hv : v ∈ R) : 1 - (bandCoordinates v).1 ∈ Icc (-1) 1 ∧
      (bandCoordinates v).2 ∈ Icc (-1) 1 :=
    ⟨⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩, hv.2⟩
  simp only [one_mul, zero_add] at hℓInj hℓImm hℓEq
  simp only [neg_one_mul, ← sub_eq_add_neg] at huInj huImm huEq
  have hx : ℓ (bandCoordinates.symm (1 / 3, 0)) = framedBandConnectorEndpoint (F i) (α 0) n₁ := by
    have hMem : (bandCoordinates (bandCoordinates.symm (1 / 3, 0))).1 ∈ Icc (-1) 1 ∧
        (bandCoordinates (bandCoordinates.symm (1 / 3, 0))).2 ∈ Icc (-1) 1 := by
      rw [bandCoordinates.apply_symm_apply]
      norm_num [mem_Icc]
    have hScale : δ i * (1 / 3) = (F i).radius / 12 := by dsimp [δ]; ring
    rw [hℓEq _ hMem, bandCoordinates.apply_symm_apply]
    change (F i).tube (α 0, (δ i * (1 / 3)) • n₁) = _
    rw [hScale]
    rfl
  have hy : u (bandCoordinates.symm (2 / 3, 0)) = framedBandConnectorEndpoint (F j) (β 0) n₂ := by
    have hMem : 1 - (bandCoordinates (bandCoordinates.symm (2 / 3, 0))).1 ∈ Icc (-1) 1 ∧
        (bandCoordinates (bandCoordinates.symm (2 / 3, 0))).2 ∈ Icc (-1) 1 := by
      rw [bandCoordinates.apply_symm_apply]
      norm_num [mem_Icc]
    have hScale : δ j * (1 - 2 / 3) = (F j).radius / 12 := by dsimp [δ]; ring
    rw [huEq _ hMem, bandCoordinates.apply_symm_apply]
    change (F j).tube (β 0, (δ j * (1 - 2 / 3)) • n₂) = _
    rw [hScale]
    rfl
  let : MetricSpace ι := TopologicalSpace.metrizableSpaceMetric ι
  let : ChartedSpace (Euc 0) ι := ChartedSpace.ofDiscreteTopology
  let : IsManifold (𝓡 0) ∞ ι := IsManifold.of_discreteTopology ∞
  let : ChartedSpace (Euc 0 × Euc 1) (ι × Circle) := prodChartedSpace (Euc 0) ι (Euc 1) Circle
  let S := (𝓡 0).prod (𝓡 1)
  have hS : J (Euc 0 × Euc 1) = S := modelWithCornersSelf_prod
  let : IsManifold (J (Euc 0 × Euc 1)) ∞ (ι × Circle) := by
    rw [hS]
    exact IsManifold.prod ι Circle
  let e : (Euc 0 × Euc 1) ≃L[ℝ] Euc 1 := ContinuousLinearEquiv.ofFinrankEq (by simp [Euc, finrank_prod])
  let : ChartedSpace (Euc 1) (ι × Circle) := realLinearChartedSpace e
  let : IsManifold (𝓡 1) ∞ (ι × Circle) := realLinearChartedSpace_isManifold e
  let k (v : ι × Circle) := (F v.1).core v.2
  have hCore (l : ι) : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ (F l).core := by
    have h := (F l).smooth.comp_contMDiff
      (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓡 1) ((𝓡 1).prod (J (Euc r))) ∞
        (fun z : Circle => (z, (0 : Euc r)))) (fun z => by rw [(F l).tube_source]; exact
          ⟨mem_univ _, mem_ball_self (F l).radius_pos⟩)
    exact (funext (F l).tube_core) ▸ h
  have hkProd : ContMDiff (J (Euc 0 × Euc 1)) (J (Euc (r + 1))) ∞ k := by
    rw [hS]
    intro v
    have hEq : k =ᶠ[𝓝 v] (F v.1).core ∘ Prod.snd := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({v.1} : Set ι)).mem_nhds (mem_singleton v.1))] with z hz
      change z.1 ∈ ({v.1} : Set ι) at hz
      simp [k, mem_singleton_iff.mp hz]
    exact ((hCore v.1).comp contMDiff_snd v).congr_of_eventuallyEq hEq
  have hk : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ k :=
    hkProd.comp (contMDiff_id_from_realLinearChartedSpace e)
  have hkRange : range k = ⋃ l, range (F l).core := by
    ext z
    constructor
    · rintro ⟨⟨l, w⟩, hw⟩
      exact mem_iUnion.mpr ⟨l, w, hw⟩
    · intro hz
      obtain ⟨l, w, hw⟩ := mem_iUnion.mp hz
      exact ⟨(l, w), hw⟩
  have hLR : Disjoint (ℓ '' L) (u '' R) :=
    (hDisj hij).mono ((image_subset_range _ _).trans hℓT) ((image_subset_range _ _).trans huT)
  have hℓAvoid (v : BandPlane) (hv : v ∈ L) (hPos : 0 < (bandCoordinates v).1) : ℓ v ∉ range k := by
    rw [hkRange, hℓEq _ (hLSub _ hv)]
    apply framedBand_tube_point_avoids_cores F hDisj
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hδ i) hPos), hn₁, mul_one]
      exact (mul_le_of_le_one_right (hδ i).le (hLSub _ hv).1.2).trans_lt (by linarith [hδR i, hδ i])
    · intro h
      have hn := (smul_eq_zero.mp h).resolve_left (mul_ne_zero (hδ i).ne' hPos.ne')
      simp [hn] at hn₁
  have huAvoid (v : BandPlane) (hv : v ∈ R) (hLess : (bandCoordinates v).1 < 1) : u v ∉ range k := by
    have hPos := sub_pos.mpr hLess
    rw [hkRange, huEq _ (hRSub _ hv)]
    apply framedBand_tube_point_avoids_cores F hDisj
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hδ j) hPos), hn₂, mul_one]
      exact (mul_le_of_le_one_right (hδ j).le (hRSub _ hv).1.2).trans_lt (by linarith [hδR j, hδ j])
    · intro h
      have hn := (smul_eq_zero.mp h).resolve_left (mul_ne_zero (hδ j).ne' hPos.ne')
      simp [hn] at hn₂
  obtain ⟨f, g, hg, hf, hEmb, hImm, hGL, hGR, _, hAvoid, hHom⟩ :=
    exists_immersed_embedded_band_with_end_collars ℓ u hℓ hu q hx hy hk
      (by simpa [Euc] using hr) (by simp; omega) hW hQW
      (fun v hv w hw he => hℓInj (hLSub v hv) (hLSub w hw) he)
      (fun v hv w hw he => huInj (hRSub v hv) (hRSub w hw) he) hLR
      (fun v hv => hℓImm v (hLSub v hv)) (fun v hv => huImm v (hRSub v hv)) hℓAvoid huAvoid
  exact ⟨q, ⟨H⟩, f, g, hg, hf, hEmb, hImm,
    fun v hv => (hGL hv).trans (hℓEq v (hLSub v hv)),
    fun v hv => (hGR hv).trans (huEq v (hRSub v hv)),
    fun v hv h₁ h₂ => hkRange ▸ hAvoid v hv h₁ h₂, hHom⟩

end

end Uniruledness.AbelianCover
