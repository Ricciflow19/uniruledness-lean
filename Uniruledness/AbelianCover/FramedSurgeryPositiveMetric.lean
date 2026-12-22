import Uniruledness.AbelianCover.FramedSurgeryExteriorCover
import Uniruledness.AbelianCover.SurgeryCylinderTangentMetric
import Uniruledness.AbelianCover.NativeSurgeryHandleCoordinateModel
import Uniruledness.AbelianCover.RealModelTangentMaps
import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates

/-! Compact PSC surgery gluing from an exterior metric with a standard cylindrical end. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {I E V M : Type u} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Coord (I : Type u) (n : ℕ) := I ⊕ Fin n → ℝ
private abbrev Model (I : Type u) (n : ℕ) [Fintype I] := 𝓘(ℝ, Coord I n)
private abbrev Cylinder (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] :=
  (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Metric (I : Type u) (n : ℕ) [Fintype I] (P : Type u) [TopologicalSpace P]
    [ChartedSpace (Coord I n) P] [IsManifold (Model I n) ∞ P] :=
  ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := P) (Model I n))

set_option maxHeartbeats 3300000 in
/-- A compact framed surgery manifold carries a native PSC metric when
its exterior carries the standard cylindrical end at a sufficiently
small sphere scale. This theorem supplies the positive handle metric
and verifies the metric gluing across the actual surgery overlap. -/
theorem exists_framedSurgery_psc_uniform_in_tube
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (b : ℝ) (hb : 0 < b) :
    ∃ c₀ > 0, ∀ (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (_ : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (_ : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a R δ : ℝ} (_ : 1 < a) (_ : a < δ) (_ : δ < b) (_ : b < R)
    (_ : tube.source = univ ×ˢ ball (0 : V) R),
    ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
      {x | a < ρ x} = (tube '' (univ ×ˢ closedBall (0 : V) a))ᶜ ∧
      (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
      ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) ∧
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let D := nativeSurgeryHandleOpen (E := E) (V := V) b
      letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
      letI : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
      let L := nativeSurgeryHandleBasis eDisk n
      letI : ChartedSpace (Coord I n) D := realLinearChartedSpace (M := D) L.symm
      letI : IsManifold (Model I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) L.symm
      ∃ (e : OpenPartialHomeomorph U D)
        (he : ContMDiffOn (Model I n) (Model I n) ∞ e e.source)
        (hei : ContMDiffOn (Model I n) (Model I n) ∞ e.symm e.target)
        (F : OpenPartialHomeomorph (Cylinder E V) U),
        e.source = {x | ρ x.1 < b} ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        F.source = {y | y.1.1 ∈ Ioo (Real.log a) (Real.log b)} ∧
        (∀ y ∈ F.source, (F y).1 = tube (y.1.2, Real.exp y.1.1 • (y.2 : V))) ∧
        ContMDiffOn (CylModel m n) (Model I n) ∞ F F.source ∧
        ContMDiffOn (Model I n) (CylModel m n) ∞ F.symm F.target ∧
        ∀ (c : ℝ), 0 < c → c ≤ c₀ → ∀ G₀ : Metric I n U,
          (∀ q : U, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ q) (chartAt (Coord I n) q q)) →
          (∀ y ∈ F.source, ∀ u w : (ℝ × Euc m) × Euc n,
            let D₀ := mfderiv (CylModel m n) (Model I n) F y;
            G₀.inner (F y) (D₀ u) (D₀ w) = framedSurgeryCylinderPairing c y u w) →
          letI := openOverlapChartedSpace (E := Coord I n) e
          letI := openOverlapGlue_isManifold e he hei
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
            ∃ G : Metric I n (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
              positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (Coord I n) q q) := by
  obtain ⟨aScale, c₀, haScale, hc₀, hCapCyl⟩ :=
    nativeSurgeryHandle_exists_psc_exact_cylinder (V := V) (n := n) (m := m)
      p₀ eDisk hDisk hn hb.le
  obtain ⟨c₁, hc₁, hCap⟩ := nativeSurgeryHandle_exists_coordinateModel_psc (V := V) (n := n) aScale haScale
    eDisk hDisk hn hb.le
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
  intro tube hTube hTubeInv a R δ ha haδ hδb hbR hTubeSource
  have ha₀ := zero_lt_one.trans ha
  have hab := haδ.trans hδb
  obtain ⟨ρ, hρ, e, hRadii, heSource, _, _, hSwap, hCover, he, hei, hCompact, hT2, hBelow⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff (m := m) (n := n) (Model I n) p₀ q₀ tube hTube hTubeInv
      ha₀ haδ hδb hbR hTubeSource
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let D := nativeSurgeryHandleOpen (E := E) (V := V) b
  change OpenPartialHomeomorph U D at e
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
  let L := nativeSurgeryHandleBasis eDisk n
  let : ChartedSpace (Coord I n) D := realLinearChartedSpace (M := D) L.symm
  let : IsManifold (Model I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) L.symm
  have hId : ContMDiff 𝓘(ℝ, E × Euc n) (Model I n) ∞ (id : D → D) :=
    contMDiff_id_to_realLinearChartedSpace (M := D) (n := ∞) L.symm
  have hId' : ContMDiff (Model I n) 𝓘(ℝ, E × Euc n) ∞ (id : D → D) :=
    contMDiff_id_from_realLinearChartedSpace (M := D) (n := ∞) L.symm
  have heSelf : ContMDiffOn (Model I n) 𝓘(ℝ, E × Euc n) ∞ (e : U → D) e.source := by
    rw [show 𝓘(ℝ, E × Euc n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact he
  have heiSelf : ContMDiffOn 𝓘(ℝ, E × Euc n) (Model I n) ∞ (e.symm : D → U) e.target := by
    rw [show 𝓘(ℝ, E × Euc n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hei
  have heCoord : ContMDiffOn (Model I n) (Model I n) ∞ (e : U → D) e.source :=
    hId.comp_contMDiffOn heSelf
  have heiCoord : ContMDiffOn (Model I n) (Model I n) ∞ (e.symm : D → U) e.target :=
    heiSelf.comp hId'.contMDiffOn (fun _ hx => hx)
  obtain ⟨F, G, hFS, hGS, hFT, hFE, hGE, hMatch, hFSm, hFI, hGSm, _⟩ :=
    exists_framedSurgery_commonCylinder (Model I n) (m := m) (n := n) p₀ q₀ tube hTube hTubeInv
      ha₀ hab hbR.le hTubeSource ρ hρ e hRadii heSource hSwap hCover
  change OpenPartialHomeomorph (Cylinder E V) U at F
  change OpenPartialHomeomorph (Cylinder E V) D at G
  have hGSelf : ContMDiffOn (CylModel m n) 𝓘(ℝ, E × Euc n) ∞ (G : Cylinder E V → D) G.source := by
    rw [show 𝓘(ℝ, E × Euc n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hGSm
  have hGCoord : ContMDiffOn (CylModel m n) (Model I n) ∞ (G : Cylinder E V → D) G.source :=
    hId.comp_contMDiffOn hGSelf
  have hExterior := framedTube_radialExterior_eq_compl_closedDisk tube ρ hab hRadii hBelow
  refine ⟨ρ, hρ, hExterior, hRadii, hBelow, e, heCoord, heiCoord, F, heSource, hSwap, hFS, hFE, hFSm, hFI, ?_⟩
  intro c hc hcSmall G₀ hPSC₀ hCyl₀
  obtain ⟨G₁, hPSC₁, hPair⟩ := hCap c hc (hcSmall.trans (min_le_right _ _))
  have hCyl₁ (y : Cylinder E V) (hy : y ∈ F.source) (u w : (ℝ × Euc m) × Euc n) :
      G₁.inner (G y) ((mfderiv (CylModel m n) (Model I n) G y) u)
        ((mfderiv (CylModel m n) (Model I n) G y) w) = framedSurgeryCylinderPairing c y u w := by
    let Φ : Cylinder E V → E × Sphere V := Prod.map (logarithmicPolarHomeomorph p₀) id
    have hyG : y ∈ G.source := hGS.symm ▸ hy
    have hEq : (Subtype.val : D → E × Sphere V) ∘ G =ᶠ[𝓝 y] Φ :=
      (G.open_source.eventually_mem hyG).mono fun z hz => hGE z hz
    have hD : MDifferentiableAt (CylModel m n) (Model I n) G y :=
      (hGCoord.contMDiffAt (G.open_source.mem_nhds hyG)).mdifferentiableAt (by simp)
    let inc : D → E × Sphere V := Subtype.val
    have hDI : MDifferentiableAt (Model I n) 𝓘(ℝ, E × Euc n) inc (G y) :=
      (((contMDiff_subtype_val (U := D) (I := 𝓘(ℝ, E × Euc n))).comp hId') (G y)).mdifferentiableAt (by simp)
    have hDInc : mfderiv (Model I n) 𝓘(ℝ, E × Euc n) inc (G y) = (L : Coord I n →L[ℝ] E × Euc n) := by
      have hDI₀ : MDifferentiableAt 𝓘(ℝ, E × Euc n) 𝓘(ℝ, E × Euc n) inc (id (G y)) :=
        (contMDiff_subtype_val (U := D) (I := 𝓘(ℝ, E × Euc n)) (G y)).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
      change mfderiv (Model I n) 𝓘(ℝ, E × Euc n) (inc ∘ (id : D → D)) (G y) = _
      rw [mfderiv_comp (G y) hDI₀ ((hId' (G y)).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp))]
      rw [show mfderiv 𝓘(ℝ, E × Euc n) 𝓘(ℝ, E × Euc n) inc (id (G y)) = _ from
        mfderiv_openSubset_val D (G y), mfderiv_id_from_realLinearChartedSpace L.symm (G y)]
      rfl
    let T : (ℝ × Euc m) × Euc n →L[ℝ] Coord I n := mfderiv (CylModel m n) (Model I n) G y
    let P : (ℝ × Euc m) × Euc n →L[ℝ] (E × Euc n) :=
      mfderiv (CylModel m n) 𝓘(ℝ, E × Euc n) Φ y
    have hDΦ : P = (L : Coord I n →L[ℝ] E × Euc n).comp T := by
      have hEq' : (inc ∘ G) =ᶠ[𝓝 y] Φ := hEq
      have hEqD : (mfderiv (CylModel m n) 𝓘(ℝ, E × Euc n) (inc ∘ G) y :
          (ℝ × Euc m) × Euc n →L[ℝ] (E × Euc n)) = P := hEq'.mfderiv_eq
      exact hEqD.symm.trans ((mfderiv_comp y hDI hD).trans
        (congrArg (fun A : Coord I n →L[ℝ] E × Euc n => A.comp T) hDInc))
    have hypos : 0 < y.1.1 := by
      have hy' := hy
      rw [hFS] at hy'
      exact (Real.log_pos ha).trans hy'.1
    have h := (hCapCyl c hc (hcSmall.trans (min_le_left _ _))).2 y hypos u w
    change (nativeSurgeryHandleRiemannianMetric aScale c haScale hc).inner (Φ y) (P u) (P w) = _ at h
    have hBase : (G y).1 = Φ y := hEq.self_of_nhds
    rw [hDΦ, ← hBase] at h
    refine (hPair (G y) (T u) (T w)).trans ?_
    exact h
  have hIso (x : U) (hx : x ∈ e.source) (u w : TangentSpace (Model I n) x) :
      G₁.inner (e x) ((mfderiv (Model I n) (Model I n) e x) u)
        ((mfderiv (Model I n) (Model I n) e x) w) = G₀.inner x u w := by
    have hxF : x ∈ F '' F.source := by
      rw [F.image_source_eq_target, hFT]
      exact hx
    obtain ⟨y, hy, rfl⟩ := hxF
    let F' : PartialDiffeomorph (CylModel m n) (Model I n) (Cylinder E V) U ∞ :=
      { toPartialEquiv := F.toPartialEquiv
        open_source := F.open_source
        open_target := F.open_target
        contMDiffOn_toFun := hFSm
        contMDiffOn_invFun := hFI }
    have hLoc : IsLocalDiffeomorphAt (CylModel m n) (Model I n) ∞ F y :=
      F'.isLocalDiffeomorphAt _ _ _ hy
    have hE : MDifferentiableAt (Model I n) (Model I n) e (F y) :=
      (heCoord.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hEq : (G : Cylinder E V → D) =ᶠ[𝓝 y] e ∘ F :=
      (F.open_source.eventually_mem hy).mono fun z hz => (hMatch hz).symm
    exact tangent_isometry_of_common_pullback (CylModel m n) G₀ G₁ e F G y hLoc hE hEq
      (fun u' w' => (hCyl₁ y hy u' w').trans (hCyl₀ y hy u' w').symm) u w
  exact ⟨hCompact, hT2, exists_matchedOpenOverlap_positiveRiemannianMetric_of_tangent_isometry e
    heCoord heiCoord G₀ G₁ hPSC₀ hPSC₁ hIso⟩

/-- A matching exterior cylinder gives a native PSC metric on the compact
surgery manifold. This formulation chooses the cutoff and charts first. -/
theorem exists_framedSurgery_psc_of_cylindrical_exterior
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a b R δ : ℝ} (ha : 1 < a) (haδ : a < δ) (hδb : δ < b) (hbR : b < R)
    (hTubeSource : tube.source = univ ×ˢ ball (0 : V) R) :
    ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let D := nativeSurgeryHandleOpen (E := E) (V := V) b
      letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
      letI : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
      let L := nativeSurgeryHandleBasis eDisk n
      letI : ChartedSpace (Coord I n) D := realLinearChartedSpace (M := D) L.symm
      letI : IsManifold (Model I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) L.symm
      ∃ (e : OpenPartialHomeomorph U D)
        (he : ContMDiffOn (Model I n) (Model I n) ∞ e e.source)
        (hei : ContMDiffOn (Model I n) (Model I n) ∞ e.symm e.target)
        (F : OpenPartialHomeomorph (Cylinder E V) U),
        F.source = {y | y.1.1 ∈ Ioo (Real.log a) (Real.log b)} ∧
        (∀ y ∈ F.source, (F y).1 = tube (y.1.2, Real.exp y.1.1 • (y.2 : V))) ∧
        ∃ c₀ > 0, ∀ (c : ℝ), 0 < c → c ≤ c₀ → ∀ G₀ : Metric I n U,
          (∀ q : U, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ q) (chartAt (Coord I n) q q)) →
          (∀ y ∈ F.source, ∀ u w : (ℝ × Euc m) × Euc n,
            let D₀ := mfderiv (CylModel m n) (Model I n) F y;
            G₀.inner (F y) (D₀ u) (D₀ w) = framedSurgeryCylinderPairing c y u w) →
          letI := openOverlapChartedSpace (E := Coord I n) e
          letI := openOverlapGlue_isManifold e he hei
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
            ∃ G : Metric I n (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
              positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (Coord I n) q q) := by
  obtain ⟨c₀, hc₀, hAttach⟩ := exists_framedSurgery_psc_uniform_in_tube
    (M := M) (V := V) (m := m) (n := n) eDisk hDisk hn p₀ q₀ b (zero_lt_one.trans (ha.trans (haδ.trans hδb)))
  obtain ⟨ρ, hρ, _, _, _, e, he, hei, F, _, _, hFS, hFE, _, _, hPSC⟩ :=
    hAttach tube hTube hTubeInv ha haδ hδb hbR hTubeSource
  exact ⟨ρ, hρ, e, he, hei, F, hFS, hFE, c₀, hc₀, hPSC⟩

end

end Uniruledness.AbelianCover
