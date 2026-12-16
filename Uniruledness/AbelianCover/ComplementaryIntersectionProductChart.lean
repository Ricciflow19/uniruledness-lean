import Uniruledness.AbelianCover.FiniteTransverseIntersections

/-! Complementary transverse maps have a common smooth chart
in which their local sheets are the two coordinate axes. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D D' F P Q M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ, D) ∞ P]
  [TopologicalSpace Q] [ChartedSpace D' Q] [IsManifold 𝓘(ℝ, D') ∞ Q]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

omit [IsManifold 𝓘(ℝ, D) ∞ P] [IsManifold 𝓘(ℝ, D') ∞ Q] [IsManifold 𝓘(ℝ, F) ∞ M] in
set_option maxHeartbeats 5200000 in
/-- At a complementary transverse intersection, the two
parametrized sheets are the coordinate factor slices of a
single smooth partial diffeomorphism. -/
theorem exists_complementary_intersection_product_chart
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F)
    {x : P} {y : Q} (hMeet : e x = j y)
    (hTrans : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y) :
    ∃ (c₁ : OpenPartialHomeomorph P D) (c₂ : OpenPartialHomeomorph Q D')
      (B : OpenPartialHomeomorph (D × D') M),
      x ∈ c₁.source ∧ y ∈ c₂.source ∧ (c₁ x, c₂ y) ∈ B.source ∧ B (c₁ x, c₂ y) = e x ∧
      ContMDiffOn (Model (D × D')) (Model F) ∞ B B.source ∧
      ContMDiffOn (Model F) (Model (D × D')) ∞ B.symm B.target ∧
      (∀ u, (u, c₂ y) ∈ B.source → B (u, c₂ y) = e (c₁.symm u)) ∧
      ∀ v, (c₁ x, v) ∈ B.source → B (c₁ x, v) = j (c₂.symm v) := by
  obtain ⟨c₁, c₂, c, hx, hy, hxC, hyC, hci₁, hci₂, hc, hci, hSurj⟩ := hTrans
  let u₀ := c₁ x
  let v₀ := c₂ y
  let z₀ := (u₀, v₀)
  let L := e ∘ c₁.symm
  let R := j ∘ c₂.symm
  let L' := c ∘ L
  let R' := c ∘ R
  have hL₀ : L u₀ = e x := congrArg e (c₁.left_inv hx)
  have hR₀ : R v₀ = j y := congrArg j (c₂.left_inv hy)
  have hMeet' : R' v₀ = L' u₀ := congrArg c (hR₀.trans (hMeet.symm.trans hL₀.symm))
  let U := c₁.target ∩ L ⁻¹' c.source
  let V := c₂.target ∩ R ⁻¹' c.source
  have hL : ContMDiffOn (Model D) (Model F) ∞ L c₁.target := he.comp_contMDiffOn hci₁
  have hR : ContMDiffOn (Model D') (Model F) ∞ R c₂.target := hj.comp_contMDiffOn hci₂
  have hU : IsOpen U := hL.continuousOn.isOpen_inter_preimage c₁.open_target c.open_source
  have hV : IsOpen V := hR.continuousOn.isOpen_inter_preimage c₂.open_target c.open_source
  have hu₀ : u₀ ∈ U := ⟨c₁.map_source hx, show L u₀ ∈ c.source from hL₀.symm ▸ hxC⟩
  have hv₀ : v₀ ∈ V := ⟨c₂.map_source hy, show R v₀ ∈ c.source from hR₀.symm ▸ hyC⟩
  have hL' : ContDiffOn ℝ ∞ L' U :=
    (hc.comp (hL.mono inter_subset_left) inter_subset_right).contDiffOn
  have hR' : ContDiffOn ℝ ∞ R' V :=
    (hc.comp (hR.mono inter_subset_left) inter_subset_right).contDiffOn
  let G (z : D × D') := L' z.1 + R' z.2 - L' u₀
  have hLeft : MapsTo (Prod.fst : D × D' → D) (U ×ˢ V) U := fun _ hz => hz.1
  have hRight : MapsTo (Prod.snd : D × D' → D') (U ×ˢ V) V := fun _ hz => hz.2
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ V) :=
    ((hL'.comp contDiff_fst.contDiffOn hLeft).add
      (hR'.comp contDiff_snd.contDiffOn hRight)).sub contDiffOn_const
  have hG₀ : G z₀ = c (e x) := by
    change L' u₀ + R' v₀ - L' u₀ = c (e x)
    rw [add_sub_cancel_left]
    exact congrArg c (hR₀.trans hMeet.symm)
  let A₁ := fderiv ℝ L' u₀
  let A₂ := fderiv ℝ R' v₀
  let A := A₁.comp (ContinuousLinearMap.fst ℝ D D') +
    A₂.comp (ContinuousLinearMap.snd ℝ D D')
  have hD₁ : HasFDerivAt (L' ∘ Prod.fst) (A₁.comp (ContinuousLinearMap.fst ℝ D D')) z₀ :=
    (((hL'.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt).comp
      z₀ (ContinuousLinearMap.fst ℝ D D').hasFDerivAt
  have hD₂ : HasFDerivAt (R' ∘ Prod.snd) (A₂.comp (ContinuousLinearMap.snd ℝ D D')) z₀ :=
    (((hR'.contDiffAt (hV.mem_nhds hv₀)).differentiableAt (by simp)).hasFDerivAt).comp
      z₀ (ContinuousLinearMap.snd ℝ D D').hasFDerivAt
  have hD : HasFDerivAt G A z₀ := (hD₁.add hD₂).sub_const _
  have hDiff : fderiv ℝ (intersectionEquationInCharts e j c₁ c₂ c) z₀ =
      A₁.comp (ContinuousLinearMap.fst ℝ D D') - A₂.comp (ContinuousLinearMap.snd ℝ D D') :=
    (hD₁.sub hD₂).fderiv
  have hOnto : Surjective A := by
    change Surjective (fderiv ℝ (intersectionEquationInCharts e j c₁ c₂ c) z₀) at hSurj
    rw [hDiff] at hSurj
    intro w
    obtain ⟨⟨r, s⟩, hs⟩ := hSurj w
    refine ⟨(r, -s), ?_⟩
    change A₁ r + A₂ (-s) = w
    rw [map_neg]
    change A₁ r - A₂ s = w at hs
    simpa only [sub_eq_add_neg] using hs
  have hInj : Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_prod, hDim])).mpr hOnto
  let Aeq := (LinearEquiv.ofBijective A.toLinearMap ⟨hInj, hOnto⟩).toContinuousLinearEquiv
  have hNear : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ G z := by
    filter_upwards [(hU.prod hV).eventually_mem (show z₀ ∈ U ×ˢ V from ⟨hu₀, hv₀⟩)] with z hz
    exact hG.contDiffAt ((hU.prod hV).mem_nhds hz)
  let : CompleteSpace (D × D') := FiniteDimensional.completeSpace ℝ (D × D')
  obtain ⟨T₀, hT₀, hEq, hTsm, hTinv⟩ := exists_normed_openLocalDiffeomorph G z₀ Aeq hNear hD
  let T := T₀.restrOpen (U ×ˢ V) (hU.prod hV)
  let B := T.trans c.symm
  have hIn : z₀ ∈ T.source := ⟨hT₀, hu₀, hv₀⟩
  have hEqT : (T : D × D' → F) = G := hEq
  have hz₀ : z₀ ∈ B.source := ⟨hIn, by
    change T z₀ ∈ c.target
    rw [hEqT, hG₀]
    exact c.map_source hxC⟩
  have hB : ContMDiffOn (Model (D × D')) (Model F) ∞ B B.source :=
    hci.comp ((hTsm.mono (inter_subset_left.trans inter_subset_left)).contMDiffOn) inter_subset_right
  have hBi : ContMDiffOn (Model F) (Model (D × D')) ∞ B.symm B.target := by
    rw [show B.symm = c.trans T.symm from rfl]
    exact ((hTinv.mono (show T.target ⊆ T₀.target from inter_subset_left)).contMDiffOn).comp
      (hc.mono inter_subset_left) inter_subset_right
  refine ⟨c₁, c₂, B, hx, hy, hz₀, ?_, hB, hBi, ?_, ?_⟩
  · change c.symm (T z₀) = e x
    rw [hEqT, hG₀, c.left_inv hxC]
  · intro u hu
    have hu' : u ∈ U := hu.1.2.1
    change c.symm (T (u, v₀)) = L u
    rw [hEqT, show G (u, v₀) = L' u from by dsimp [G]; rw [hMeet', add_sub_cancel_right],
      show L' u = c (L u) from rfl, c.left_inv hu'.2]
  · intro v hv
    have hv' : v ∈ V := hv.1.2.2
    change c.symm (T (u₀, v)) = R v
    rw [hEqT, show G (u₀, v) = R' v from add_sub_cancel_left _ _,
      show R' v = c (R v) from rfl, c.left_inv hv'.2]

omit [IsManifold 𝓘(ℝ, D) ∞ P] [IsManifold 𝓘(ℝ, D') ∞ Q] [IsManifold 𝓘(ℝ, F) ∞ M] in
set_option maxHeartbeats 5300000 in
/-- For two closed embedded sheets, the local factor slices
are their full intersections with a sufficiently small target
neighborhood. -/
theorem exists_complementary_closedIntersection_product_chart
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (heEmb : IsClosedEmbedding e) (hjEmb : IsClosedEmbedding j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F)
    {x : P} {y : Q} (hMeet : e x = j y)
    (hTrans : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y) :
    ∃ (u₀ : D) (v₀ : D') (B : OpenPartialHomeomorph (D × D') M),
      (u₀, v₀) ∈ B.source ∧ B (u₀, v₀) = e x ∧
      ContMDiffOn (Model (D × D')) (Model F) ∞ B B.source ∧
      ContMDiffOn (Model F) (Model (D × D')) ∞ B.symm B.target ∧
      ∀ z ∈ B.source, (B z ∈ range e ↔ z.2 = v₀) ∧
        (B z ∈ range j ↔ z.1 = u₀) := by
  obtain ⟨c₁, c₂, B, hx, hy, hz, hB₀, hB, hBi, hFirst, hSecond⟩ :=
    exists_complementary_intersection_product_chart e j he hj hDim hMeet hTrans
  obtain ⟨U, V, hU, hu, hV, hv, hUV⟩ := mem_nhds_prod_iff'.mp (B.open_source.mem_nhds hz)
  let P₀ := c₁.source ∩ c₁ ⁻¹' U
  let Q₀ := c₂.source ∩ c₂ ⁻¹' V
  have hP₀ : IsOpen P₀ := c₁.continuousOn.isOpen_inter_preimage c₁.open_source hU
  have hQ₀ : IsOpen Q₀ := c₂.continuousOn.isOpen_inter_preimage c₂.open_source hV
  let O := (e '' P₀ᶜ)ᶜ ∩ (j '' Q₀ᶜ)ᶜ
  have hO : IsOpen O := (heEmb.isClosedMap _ hP₀.isClosed_compl).isOpen_compl.inter
    (hjEmb.isClosedMap _ hQ₀.isClosed_compl).isOpen_compl
  have hO₀ : e x ∈ O := by
    constructor
    · rintro ⟨x', hx', heq⟩
      exact hx' ((heEmb.injective heq).symm ▸ ⟨hx, hu⟩)
    · rintro ⟨y', hy', heq⟩
      exact hy' ((hjEmb.injective (heq.trans hMeet)).symm ▸ ⟨hy, hv⟩)
  let W := (U ×ˢ V) ∩ B ⁻¹' O
  have hW : IsOpen W := (B.continuousOn.mono hUV).isOpen_inter_preimage (hU.prod hV) hO
  let T := B.restrOpen W hW
  have hTsrc : T.source ⊆ B.source := inter_subset_left
  have hBO : B (c₁ x, c₂ y) ∈ O := hB₀.symm ▸ hO₀
  have hT₀ : (c₁ x, c₂ y) ∈ T.source := ⟨hz, ⟨⟨hu, hv⟩, hBO⟩⟩
  have hT : ContMDiffOn (Model (D × D')) (Model F) ∞ T T.source :=
    hB.mono inter_subset_left
  have hTi : ContMDiffOn (Model F) (Model (D × D')) ∞ T.symm T.target :=
    hBi.mono inter_subset_left
  refine ⟨c₁ x, c₂ y, T, hT₀, hB₀, hT, hTi, ?_⟩
  intro z hzT
  have hzB : z ∈ B.source := hTsrc hzT
  have hzO : B z ∈ O := hzT.2.2
  constructor
  · constructor
    · rintro ⟨r, hr⟩
      have hr₀ : r ∈ P₀ := by
        by_contra h
        exact hzO.1 ⟨r, h, hr⟩
      have hw : (c₁ r, c₂ y) ∈ B.source := hUV ⟨hr₀.2, hv⟩
      have hEq : B (c₁ r, c₂ y) = B z := by
        rw [hFirst _ hw, c₁.left_inv hr₀.1]
        exact hr
      exact (congrArg Prod.snd (B.injOn hw hzB hEq)).symm
    · intro h
      have hw : (z.1, c₂ y) = z := Prod.ext rfl h.symm
      have hIn : (z.1, c₂ y) ∈ B.source := hw.symm ▸ hzB
      exact ⟨c₁.symm z.1, (hFirst z.1 hIn).symm.trans (congrArg B hw)⟩
  · constructor
    · rintro ⟨r, hr⟩
      have hr₀ : r ∈ Q₀ := by
        by_contra h
        exact hzO.2 ⟨r, h, hr⟩
      have hw : (c₁ x, c₂ r) ∈ B.source := hUV ⟨hu, hr₀.2⟩
      have hEq : B (c₁ x, c₂ r) = B z := by
        rw [hSecond _ hw, c₂.left_inv hr₀.1]
        exact hr
      exact (congrArg Prod.fst (B.injOn hw hzB hEq)).symm
    · intro h
      have hw : (c₁ x, z.2) = z := Prod.ext h.symm rfl
      have hIn : (c₁ x, z.2) ∈ B.source := hw.symm ▸ hzB
      exact ⟨c₂.symm z.2, (hSecond z.2 hIn).symm.trans (congrArg B hw)⟩

end

end Uniruledness.AbelianCover
