import Uniruledness.AbelianCover.HeightChartSupportedConjugation
import Uniruledness.AbelianCover.NormalizeHeightTubeTransition
import Uniruledness.AbelianCover.MorseEndpointParameterCoordinates
import Uniruledness.AbelianCover.SubspacePreservingFramePath

/-! Align a regular Morse wing with a common height chart while
preserving the limiting slice on which its disk lies. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M]

omit [FiniteDimensional ℝ E] [Nontrivial E] [Nontrivial V] in
private theorem linear_equiv_preserves_vertical_iff
    (A : (E × V) ≃L[ℝ] (E × V))
    (h : ∀ y : V, (A (0, y)).1 = 0) (z : E × V) : (A z).1 = 0 ↔ z.1 = 0 := by
  let L := (ContinuousLinearMap.snd ℝ E V).comp (A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E V))
  have hI : Injective L := by
    intro v w hvw
    exact congrArg Prod.snd (A.injective (Prod.ext ((h v).trans (h w).symm) hvw))
  have hS := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hI
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := hS (A z).2
    have he : A (0, v) = A z := Prod.ext ((h v).trans hz.symm) hv
    exact (congrArg Prod.fst (A.injective he)).symm
  · rintro hz
    rw [show z = (0, z.2) from Prod.ext hz rfl]
    exact h z.2

set_option maxHeartbeats 13000000 in
/-- After an isometric orientation correction in each factor, a
regular height chart can be aligned to a common chart by an ambient
height-preserving diffeomorphism. The change fixes the common axis
and preserves the marked coordinate plane in the common chart. -/
theorem exists_ambient_alignment_of_regular_height_charts_preserving_vertical_plane
    (f : M → ℝ) (P C : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hP : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (hC : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ C C.source)
    (hCi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ C.symm C.target)
    (hPH : ∀ z ∈ P.source, f (P z) = z.1) (hCH : ∀ z ∈ C.source, f (C z) = z.1)
    (m : ℝ) (hAxis : ∀ᶠ t in 𝓝 m, (t, 0) ∈ P.source ∧ (t, 0) ∈ C.source ∧ P (t, 0) = C (t, 0))
    (hPlane : ∀ᶠ z : ℝ × (E × V) in 𝓝 (m, 0), z.2.1 = 0 → (C.symm (P z)).2.1 = 0) :
    ∃ (R₀ : E ≃ₗᵢ[ℝ] E) (R₁ : V ≃ₗᵢ[ℝ] V) (Ψ : OpenPartialHomeomorph M M),
      Ψ.source = univ ∧ Ψ.target = univ ∧
      ContMDiff (J D) (J D) ∞ Ψ ∧ ContMDiff (J D) (J D) ∞ Ψ.symm ∧
      (∀ x, f (Ψ x) = f x) ∧ EqOn Ψ id C.targetᶜ ∧
      (∀ t : ℝ, (t, (0 : E × V)) ∈ C.source → Ψ (C (t, 0)) = C (t, 0)) ∧
      (∀ z ∈ C.source, Ψ (C z) ∈ C.target ∧ ((C.symm (Ψ (C z))).2.1 = 0 ↔ z.2.1 = 0)) ∧
      (fun z : ℝ × (E × V) => Ψ (P (z.1, (R₀ z.2.1, R₁ z.2.2)))) =ᶠ[𝓝 (m, 0)] C := by
  let Z := E × V
  let S := P.trans C.symm
  obtain ⟨hmP, hmC, hmPC⟩ := hAxis.self_of_nhds
  have hmS : (m, (0 : E × V)) ∈ S.source := by
    refine ⟨hmP, ?_⟩
    change P (m, 0) ∈ C.target
    rw [hmPC]
    exact C.map_source hmC
  have hS : ContMDiffOn (J (ℝ × Z)) (J (ℝ × Z)) ∞ S S.source :=
    hCi.comp (hP.mono inter_subset_left) inter_subset_right
  have hSH (z : ℝ × Z) (hz : z ∈ S.source) : (S z).1 = z.1 := by
    have he : C (S z) = P z := C.right_inv hz.2
    have hSrc : S z ∈ C.source := C.map_target hz.2
    rw [← hCH (S z) hSrc, he, hPH _ hz.1]
  obtain ⟨A, hA⟩ := exists_height_tube_transition_normal_equiv (E := D) f P C
    (hP.comp contMDiff_height_product_to_normed_id.contMDiffOn (mapsTo_id _))
    (contMDiff_height_normed_to_product_id.comp_contMDiffOn hPi)
    (hC.comp contMDiff_height_product_to_normed_id.contMDiffOn (mapsTo_id _))
    (contMDiff_height_normed_to_product_id.comp_contMDiffOn hCi)
    hPH hCH m hmP hmC hmPC
  let F (w : Z) := (S (m, w)).2
  have hF : DifferentiableAt ℝ F 0 :=
    (hS.contDiffOn.contDiffAt (S.open_source.mem_nhds hmS)).snd.comp 0
      (contDiff_const.prodMk contDiff_id).contDiffAt |>.differentiableAt (by simp)
  have hSF₀ : ∀ᶠ t in 𝓝 m, S (t, (0 : Z)) = (t, 0) := by
    filter_upwards [hAxis] with t ht
    change C.symm (P (t, 0)) = (t, 0)
    rw [ht.2.2, C.left_inv ht.2.1]
  have hAPlane (v : V) : (A (0, v)).1 = 0 := by
    let g (t : ℝ) : Z := t • ((0 : E), v)
    have hG₀ : g 0 = 0 := zero_smul ℝ _
    have hg : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ ((0 : E), v)) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℝ ((0 : E), v)).hasFDerivAt
    have hFD : HasFDerivAt F A.toContinuousLinearMap (g 0) := by
      rw [hG₀, hA]
      exact hF.hasFDerivAt
    have hDer := (hFD.comp 0 hg).fst
    have hNear : Tendsto (fun t : ℝ => (m, g t)) (𝓝 0) (𝓝 (m, (0 : Z))) := by
      rw [← hG₀]
      exact (continuousAt_const.prodMk hg.continuousAt).tendsto
    have he : (fun t : ℝ => (F (g t)).1) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hNear.eventually hPlane] with t ht
      exact ht (by change t • (0 : E) = 0; exact smul_zero _)
    have hZ := hDer.fderiv
    change fderiv ℝ (fun t => (F (g t)).1) 0 = _ at hZ
    rw [he.fderiv_eq, show (fun _ : ℝ => (0 : E)) = Function.const ℝ 0 from rfl, fderiv_const] at hZ
    have hz := congrArg (fun L : ℝ →L[ℝ] E => L 1) hZ
    change (0 : E) = (A ((1 : ℝ) • ((0 : E), v))).1 at hz
    rw [one_smul] at hz
    exact hz.symm
  obtain ⟨R₀, R₁, B, hB, hB₀, hB₁, hBP⟩ :=
    exists_subspace_preserving_corrected_frame_path A (linear_equiv_preserves_vertical_iff A hAPlane)
  let R := R₀.toContinuousLinearEquiv.prodCongr R₁.toContinuousLinearEquiv
  let H (z : ℝ × Z) := (z.1, R z.2)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (R.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hH₀ : H (m, 0) = (m, 0) := Prod.ext rfl (map_zero R)
  have hHt : Tendsto H (𝓝 (m, (0 : Z))) (𝓝 (m, (0 : Z))) := by
    simpa only [hH₀] using (hH.continuous.continuousAt (x := (m, (0 : Z)))).tendsto
  let G := S ∘ H
  obtain ⟨O, hOS, hO, hmO⟩ := mem_nhds_iff.mp
    ((hHt.eventually ((S.open_source.eventually_mem hmS).and hPlane)).and (C.open_source.eventually_mem hmC))
  have hSRC : O ⊆ C.source := fun _ hz => (hOS hz).2
  have hSO (z : ℝ × Z) (hz : z ∈ O) : H z ∈ S.source := (hOS hz).1.1
  have hG : ContDiffOn ℝ ∞ G O := hS.contDiffOn.comp hH.contDiffOn hSO
  have hGH (z : ℝ × Z) (hz : z ∈ O) : (G z).1 = z.1 := hSH (H z) (hSO z hz)
  have hGA : ∀ᶠ t in 𝓝 m, G (t, (0 : Z)) = (t, 0) := by
    filter_upwards [hSF₀] with t ht
    change S (t, R 0) = (t, 0)
    rw [map_zero, ht]
  have hGL (z : ℝ × Z) (hz : z ∈ O) (hVert : z.2 ∈ verticalMorseSubmodule E V) :
      (G z).2 ∈ verticalMorseSubmodule E V := by
    apply (hOS hz).1.2
    change R₀ z.2.1 = 0
    rw [mem_verticalMorseSubmodule] at hVert
    rw [hVert, map_zero]
  have hGD : fderiv ℝ (fun w : Z => (G (m, w)).2) 0 = (B 1).toContinuousLinearMap := by
    have hF' : HasFDerivAt F A.toContinuousLinearMap (R.toContinuousLinearMap 0) := by
      rw [map_zero, hA]
      exact hF.hasFDerivAt
    have he := (hF'.comp 0 (R.toContinuousLinearMap.hasFDerivAt (x := (0 : Z)))).fderiv
    exact he.trans hB₁.symm
  obtain ⟨K, T, hK, hKO, hTs, hTt, hT, hTi, hOff, hTG, hTH, hTA, hTL⟩ :=
    exists_supported_height_germ_extension_of_linear_path G hO hmO hG hGH hGA
      (verticalMorseSubmodule E V) hGL B hB hB₀ (fun t z => hBP t z) hGD
  have hLeft (z : ℝ × Z) : T.symm (T z) = z := T.left_inv (hTs.symm ▸ mem_univ z)
  have hRight (z : ℝ × Z) : T (T.symm z) = z := T.right_inv (hTt.symm ▸ mem_univ z)
  have hOffI : EqOn T.symm id Kᶜ := by
    intro z hz
    have he := hLeft z
    rwa [hOff hz] at he
  have hTHi (z : ℝ × Z) : (T.symm z).1 = z.1 :=
    (hTH (T.symm z)).symm.trans (congrArg Prod.fst (hRight z))
  obtain ⟨Ψ, hΨs, hΨt, hΨ, hΨi, hΨH, hOffΨ, hLocal, _⟩ :=
    exists_height_preserving_ambient_extension_of_supported_chart_map f C hC hCi hCH
      T.symm hTt hTs hTi hT hTHi hK (hKO.trans hSRC) hOffI
  refine ⟨R₀, R₁, Ψ, hΨs, hΨt, hΨ, hΨi, hΨH, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hOffΨ (fun h => hx (by obtain ⟨z, hz, rfl⟩ := h; exact C.map_source (hSRC (hKO hz))))
  · intro t ht
    have he := (hLocal (t, 0) ht).2
    have he' := hLeft (t, 0)
    rw [hTA] at he'
    rw [he, he']
  · intro z hz
    obtain ⟨hSrc, he⟩ := hLocal z hz
    rw [he, C.left_inv hSrc]
    refine ⟨C.map_source hSrc, ?_⟩
    have h := (hTL (T.symm z)).symm
    rw [hRight z] at h
    exact h
  · filter_upwards [hTG, hO.eventually_mem hmO] with z ht hz
    have hS' := hSO z hz
    have hSrc : G z ∈ C.source := C.map_target hS'.2
    have hEq : C (G z) = P (H z) := C.right_inv hS'.2
    change Ψ (P (H z)) = C z
    rw [← hEq, (hLocal (G z) hSrc).2, ← ht, hLeft]

set_option maxHeartbeats 6900000 in
/-- The alignment preserving the first coordinate plane is obtained
by exchanging the two transverse factors. -/
theorem exists_ambient_alignment_of_regular_height_charts_preserving_horizontal_plane
    (f : M → ℝ) (P C : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hP : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (hC : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ C C.source)
    (hCi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ C.symm C.target)
    (hPH : ∀ z ∈ P.source, f (P z) = z.1) (hCH : ∀ z ∈ C.source, f (C z) = z.1)
    (m : ℝ) (hAxis : ∀ᶠ t in 𝓝 m, (t, 0) ∈ P.source ∧ (t, 0) ∈ C.source ∧ P (t, 0) = C (t, 0))
    (hPlane : ∀ᶠ z : ℝ × (E × V) in 𝓝 (m, 0), z.2.2 = 0 → (C.symm (P z)).2.2 = 0) :
    ∃ (R₀ : E ≃ₗᵢ[ℝ] E) (R₁ : V ≃ₗᵢ[ℝ] V) (Ψ : OpenPartialHomeomorph M M),
      Ψ.source = univ ∧ Ψ.target = univ ∧
      ContMDiff (J D) (J D) ∞ Ψ ∧ ContMDiff (J D) (J D) ∞ Ψ.symm ∧
      (∀ x, f (Ψ x) = f x) ∧ EqOn Ψ id C.targetᶜ ∧
      (∀ t : ℝ, (t, (0 : E × V)) ∈ C.source → Ψ (C (t, 0)) = C (t, 0)) ∧
      (∀ z ∈ C.source, Ψ (C z) ∈ C.target ∧ ((C.symm (Ψ (C z))).2.2 = 0 ↔ z.2.2 = 0)) ∧
      (fun z : ℝ × (E × V) => Ψ (P (z.1, (R₀ z.2.1, R₁ z.2.2)))) =ᶠ[𝓝 (m, 0)] C := by
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ V E)
  let S := L.toHomeomorph.toOpenPartialHomeomorph
  let P' := S.trans P
  let C' := S.trans C
  have hS : ContMDiff (J (ℝ × (V × E))) (J (ℝ × (E × V))) ∞ S := L.contDiff.contMDiff
  have hSi : ContMDiff (J (ℝ × (E × V))) (J (ℝ × (V × E))) ∞ S.symm := L.symm.contDiff.contMDiff
  have hP' : ContMDiffOn (J (ℝ × (V × E))) (J D) ∞ P' P'.source :=
    hP.comp hS.contMDiffOn inter_subset_right
  have hP'i : ContMDiffOn (J D) (J (ℝ × (V × E))) ∞ P'.symm P'.target :=
    hSi.comp_contMDiffOn (hPi.mono inter_subset_left)
  have hC' : ContMDiffOn (J (ℝ × (V × E))) (J D) ∞ C' C'.source :=
    hC.comp hS.contMDiffOn inter_subset_right
  have hC'i : ContMDiffOn (J D) (J (ℝ × (V × E))) ∞ C'.symm C'.target :=
    hSi.comp_contMDiffOn (hCi.mono inter_subset_left)
  have hAxis' : ∀ᶠ t in 𝓝 m, (t, 0) ∈ P'.source ∧ (t, 0) ∈ C'.source ∧ P' (t, 0) = C' (t, 0) :=
    hAxis.mono fun _ ht => ⟨⟨mem_univ _, ht.1⟩, ⟨mem_univ _, ht.2.1⟩, ht.2.2⟩
  have hNear : Tendsto S (𝓝 (m, (0 : V × E))) (𝓝 (m, (0 : E × V))) := hS.continuous.continuousAt
  have hPlane' : ∀ᶠ z : ℝ × (V × E) in 𝓝 (m, 0), z.2.1 = 0 → (C'.symm (P' z)).2.1 = 0 :=
    hNear.eventually hPlane
  obtain ⟨R₁, R₀, Ψ, hΨs, hΨt, hΨ, hΨi, hΨH, hOff, hFix, hMap, hEq⟩ :=
    exists_ambient_alignment_of_regular_height_charts_preserving_vertical_plane f P' C'
      hP' hP'i hC' hC'i (fun z hz => hPH (S z) hz.2) (fun z hz => hCH (S z) hz.2) m hAxis' hPlane'
  have hCT : C'.target = C.target := by
    change (C.symm.trans S.symm).source = C.target
    simp [S]
  have hNearI : Tendsto S.symm (𝓝 (m, (0 : E × V))) (𝓝 (m, (0 : V × E))) := hSi.continuous.continuousAt
  refine ⟨R₀, R₁, Ψ, hΨs, hΨt, hΨ, hΨi, hΨH, hCT ▸ hOff,
    fun t ht => hFix t ⟨mem_univ _, ht⟩, ?_, hNearI.eventually hEq⟩
  · intro z hz
    have he := hMap (S.symm z) ⟨mem_univ _, hz⟩
    rw [hCT] at he
    exact he


end

end Uniruledness.AbelianCover
