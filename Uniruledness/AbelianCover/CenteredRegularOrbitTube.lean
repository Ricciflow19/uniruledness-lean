import Uniruledness.AbelianCover.RegularOrbitTubeChart

/-! A regular orbit tube centered on one specified
trajectory, with a prescribed transverse vector space
and with height as its first coordinate. -/

namespace Uniruledness.AbelianCover

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} {V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 4900000 in
/-- A regular tube along the orbit of a chosen point in
the reference level, using any transverse model of the
correct dimension. Its zero section follows that orbit. -/
theorem exists_centered_regular_orbit_tube
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model (I → ℝ)) x)
    (hW : ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model (I → ℝ)) R f x (W x))
    {l u b : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f x (W x))
    (hb : b ∈ Ioo l u) {d : ℕ} (B : RegularLevelAtlas (I := I) f b d)
    (hDim : finrank ℝ V = d) (x : {y : M // f y = b}) :
    ∃ (A : Set V) (T : OpenPartialHomeomorph (ℝ × V) M),
      IsOpen A ∧ 0 ∈ A ∧ T.source = Ioo l u ×ˢ A ∧
      ContMDiffOn (R.prod (Model V)) (Model (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (Model (I → ℝ)) (R.prod (Model V)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = z.1) ∧ T (b, 0) = x.val ∧
      ∀ s ∈ Ioo l u, ∃ t, T (s, 0) = Φ (x.val, t) := by
  let N := {y : M // f y = b}
  let := B.chartedSpace
  let := B.isManifold
  let : Nonempty N := ⟨x⟩
  obtain ⟨C, τ, hCS, _, hC, hCi, _, hFlowC, hHeight, _, hBase⟩ :=
    exists_regularBand_orbitChart f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hK hPos hb B
  let c := chartAt (Fin d → ℝ) x
  let L := (LinearEquiv.ofFinrankEq V (Fin d → ℝ)
    (hDim.trans (Module.finrank_fin_fun (R := ℝ) (n := d)).symm)).toContinuousLinearEquiv
  let D := (L.toHomeomorph.trans (Homeomorph.addLeft (c x))).toOpenPartialHomeomorph
  let K := D.trans c.symm
  have hcx : x ∈ c.source := mem_chart_source _ _
  have hD₀ : D 0 = c x := by
    change c x + L 0 = c x
    rw [map_zero, add_zero]
  have hK₀ : (0 : V) ∈ K.source := by
    refine ⟨mem_univ _, ?_⟩
    change D 0 ∈ c.target
    rw [hD₀]
    exact c.map_source hcx
  have hKx : K 0 = x := by
    change c.symm (D 0) = x
    rw [hD₀, c.left_inv hcx]
  have hD : ContMDiff (Model V) (Model (Fin d → ℝ)) ∞ D :=
    contMDiff_const.add L.toContinuousLinearMap.contDiff.contMDiff
  have hDi : ContMDiff (Model (Fin d → ℝ)) (Model V) ∞ D.symm :=
    L.symm.toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_const.add contMDiff_id)
  have hKsm : ContMDiffOn (Model V) (Model (Fin d → ℝ)) ∞ K K.source :=
    contMDiffOn_chart_symm.comp hD.contMDiffOn inter_subset_right
  have hKsi : ContMDiffOn (Model (Fin d → ℝ)) (Model V) ∞ K.symm K.target :=
    hDi.comp_contMDiffOn (contMDiffOn_chart.mono inter_subset_left)
  obtain ⟨T₀, hT₀Src, hT₀, hT₀i, hT₀Eq, hT₀Height, hT₀b, _⟩ :=
    exists_regular_orbit_tube_chart f Subtype.val Φ hAdd C hC hCi hCS hHeight hBase
      (fun z => τ (z.1.val, z.2)) (fun z _ => hFlowC z) K hKsm hKsi
  let S := (Homeomorph.prodComm ℝ V).toOpenPartialHomeomorph
  let T := S.trans T₀
  have hS : ContMDiff (R.prod (Model V)) ((Model V).prod R) ∞ S :=
    contMDiff_snd.prodMk contMDiff_fst
  have hSi : ContMDiff ((Model V).prod R) (R.prod (Model V)) ∞ S.symm :=
    contMDiff_snd.prodMk contMDiff_fst
  have hTS : T.source = Ioo l u ×ˢ K.source := by
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have hz' : (z.2, z.1) ∈ K.source ×ˢ Ioo l u := hT₀Src ▸ (show S z ∈ T₀.source from hz.2)
      exact ⟨hz'.2, hz'.1⟩
    · have hz' : (z.2, z.1) ∈ T₀.source := hT₀Src.symm ▸ ⟨hz.2, hz.1⟩
      exact ⟨mem_univ _, hz'⟩
  have hT : ContMDiffOn (R.prod (Model V)) (Model (I → ℝ)) ∞ T T.source :=
    hT₀.comp hS.contMDiffOn inter_subset_right
  have hTi : ContMDiffOn (Model (I → ℝ)) (R.prod (Model V)) ∞ T.symm T.target :=
    hSi.comp_contMDiffOn (hT₀i.mono inter_subset_left)
  refine ⟨K.source, T, K.open_source, hK₀, hTS, hT, hTi, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : S z ∈ T₀.source := hz.2
    exact hT₀Height _ hz'
  · change T₀ (0, b) = x.val
    rw [hT₀b, hKx]
  · intro s _
    refine ⟨τ (x.val, s), ?_⟩
    change T₀ (0, s) = Φ (x.val, τ (x.val, s))
    rw [hT₀Eq, hKx, hFlowC]

end

end Uniruledness.AbelianCover
