import Uniruledness.AbelianCover.SupportedNearIdentityHeightChart

/-! A path of transverse linear isomorphisms preserving a subspace
extends to supported height-preserving diffeomorphisms. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

omit [FiniteDimensional ℝ V] in
theorem HasSupportedHeightGermExtension.comp
    {O : Set (ℝ × V)} {m : ℝ} {L : Submodule ℝ V} {G H : ℝ × V → ℝ × V}
    (hG : HasSupportedHeightGermExtension O m L G) (hH : HasSupportedHeightGermExtension O m L H) :
    HasSupportedHeightGermExtension O m L (G ∘ H) := by
  obtain ⟨K, T, hK, hKO, hTs, hTt, hT, hTi, hOff, hTG, hHeight, hAxis, hPlane⟩ := hG
  obtain ⟨A, S, hA, hAO, hSs, hSt, hS, hSi, hSoff, hSH, hSHeight, hSAxis, hSPlane⟩ := hH
  let R := S.trans T
  have hRs : R.source = univ := by simp [R, hSs, hTs]
  have hRt : R.target = univ := by
    change (T.symm.trans S.symm).source = univ
    simp [hTt, hSt]
  have hR : ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ R := hT.comp hS
  have hRi : ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ R.symm := hSi.comp hTi
  have hNear : Tendsto S (𝓝 (m, 0)) (𝓝 (m, 0)) := by
    simpa only [hSAxis] using (hS.continuous.continuousAt (x := (m, 0))).tendsto
  refine ⟨A ∪ K, R, hA.union hK, union_subset hAO hKO, hRs, hRt, hR, hRi, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h₁ : z ∈ Aᶜ := fun hzA => hz (Or.inl hzA)
    have h₂ : z ∈ Kᶜ := fun hzK => hz (Or.inr hzK)
    change T (S z) = z
    rw [hSoff h₁, id_eq, hOff h₂]; rfl
  · exact (hTG.comp_tendsto hNear).trans (hSH.fun_comp G)
  · intro z
    change (T (S z)).1 = z.1
    rw [hHeight, hSHeight]
  · intro t
    change T (S (t, 0)) = (t, 0)
    rw [hSAxis, hAxis]
  · intro z
    change (T (S z)).2 ∈ L ↔ z.2 ∈ L
    exact (hPlane (S z)).trans (hSPlane z)

private abbrev linearHeightMap (A : V →L[ℝ] V) (z : ℝ × V) : ℝ × V := (z.1, A z.2)

omit [FiniteDimensional ℝ V] in
private theorem supported_linear_height_germ_inverse
    {O : Set (ℝ × V)} {m : ℝ} {L : Submodule ℝ V} (A : V ≃L[ℝ] V)
    (hA : HasSupportedHeightGermExtension O m L (linearHeightMap A.toContinuousLinearMap)) :
    HasSupportedHeightGermExtension O m L (linearHeightMap A.symm.toContinuousLinearMap) := by
  obtain ⟨K, T, hK, hKO, hTs, hTt, hT, hTi, hOff, hTG, hHeight, hAxis, hPlane⟩ := hA
  have hLeft (z : ℝ × V) : T.symm (T z) = z := T.left_inv (hTs.symm ▸ mem_univ z)
  have hRight (z : ℝ × V) : T (T.symm z) = z := T.right_inv (hTt.symm ▸ mem_univ z)
  let H := linearHeightMap A.symm.toContinuousLinearMap
  have hH : Tendsto H (𝓝 (m, 0)) (𝓝 (m, 0)) := by
    have hCont : Continuous H := continuous_fst.prodMk (A.symm.continuous.comp continuous_snd)
    simpa only [H, linearHeightMap, ContinuousLinearEquiv.coe_coe, map_zero] using
      (hCont.continuousAt (x := (m, (0 : V)))).tendsto
  refine ⟨K, T.symm, hK, hKO, hTt, hTs, hTi, hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have he := hLeft z
    rwa [hOff hz] at he
  · filter_upwards [hTG.comp_tendsto hH] with z hz
    have he : T (H z) = z := hz.trans (Prod.ext rfl (A.apply_symm_apply _))
    exact (congrArg T.symm he).symm.trans (hLeft (H z))
  · intro z
    exact (hHeight (T.symm z)).symm.trans (congrArg Prod.fst (hRight z))
  · intro t
    simpa only [hAxis] using hLeft (t, 0)
  · intro z
    have h := hPlane (T.symm z)
    rw [hRight z] at h
    exact h.symm

set_option maxHeartbeats 9500000 in
/-- A transverse linear germ can be extended by the identity away
from a prescribed neighborhood if its linear map is joined to the
identity by a path of isomorphisms preserving the marked subspace. -/
theorem exists_supported_linear_height_germ_of_path
    {O : Set (ℝ × V)} (hO : IsOpen O) {m : ℝ} (hm : (m, (0 : V)) ∈ O)
    (L : Submodule ℝ V) (A : ℝ → V ≃L[ℝ] V)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (hA₀ : (A 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ V)
    (hPlane : ∀ t v, A t v ∈ L ↔ v ∈ L) :
    HasSupportedHeightGermExtension O m L (linearHeightMap (A 1).toContinuousLinearMap) := by
  obtain ⟨ε, hε, hExtend⟩ := exists_supported_height_germ_extension_threshold (V := V)
  let I := Icc (0 : ℝ) 1
  let : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  let P (t : I) := HasSupportedHeightGermExtension O m L (linearHeightMap (A t).toContinuousLinearMap)
  have hNear (t : I) : ∀ᶠ s in 𝓝 t, P s ↔ P t := by
    let B (s : I) := (A t).symm.trans (A s)
    let I' := ContinuousLinearMap.id ℝ V
    have hB (s : I) : (B s).toContinuousLinearMap =
        (A s).toContinuousLinearMap.comp (A t).symm.toContinuousLinearMap := rfl
    have hBCont : Continuous (fun s : I => (B s).toContinuousLinearMap - I') := by
      simp only [hB]
      exact ((hA.comp continuous_subtype_val).clm_comp continuous_const).sub continuous_const
    have hBt : (B t).toContinuousLinearMap = I' := by
      ext v
      exact (A t).apply_symm_apply v
    have hBt' : ‖(B t).toContinuousLinearMap - I'‖ = 0 := by rw [hBt, sub_self, norm_zero]
    filter_upwards [hBCont.norm.continuousAt.eventually (Iio_mem_nhds (hBt'.symm ▸ hε))] with s hs
    let Δ (z : ℝ × V) := ((B s).toContinuousLinearMap - I') z.2
    have hΔ : ContDiff ℝ ∞ Δ := ((B s).toContinuousLinearMap - I').contDiff.comp contDiff_snd
    have hΔ₀ : ∀ᶠ r in 𝓝 m, Δ (r, 0) = 0 := Eventually.of_forall fun _ => map_zero _
    have hΔD : fderiv ℝ (fun w : V => Δ (m, w)) 0 = (B s).toContinuousLinearMap - I' :=
      ((B s).toContinuousLinearMap - I').hasFDerivAt.fderiv
    have hΔL (z : ℝ × V) (_ : z ∈ O) (hz : z.2 ∈ L) : Δ z ∈ L :=
      L.sub_mem ((hPlane (s : ℝ) ((A t).symm z.2)).mpr
        ((hPlane (t : ℝ) ((A t).symm z.2)).mp (by simpa using hz))) hz
    have hMove := hExtend Δ hO hm hΔ.contDiffOn hΔ₀ (hΔD.symm ▸ hs) L hΔL
    have hΔMap : (fun z : ℝ × V => (z.1, z.2 + Δ z)) = linearHeightMap (B s).toContinuousLinearMap := by
      funext z
      change (z.1, z.2 + (B s z.2 - z.2)) = (z.1, B s z.2)
      rw [add_sub_cancel]
    rw [hΔMap] at hMove
    constructor
    · intro hsP
      have he := (supported_linear_height_germ_inverse (B s) hMove).comp hsP
      change HasSupportedHeightGermExtension O m L _ at he ⊢
      convert he using 1
      funext z
      refine Prod.ext (by rfl) ?_
      change A t z.2 = (A t) ((A s).symm (A s z.2))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · intro htP
      have he := hMove.comp htP
      change HasSupportedHeightGermExtension O m L _ at he ⊢
      convert he using 1
      funext z
      refine Prod.ext (by rfl) ?_
      change A s z.2 = A s ((A t).symm (A t z.2))
      rw [ContinuousLinearEquiv.symm_apply_apply]
  have hClopen : IsClopen {t : I | P t} := by
    refine ⟨?_, ?_⟩
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun t ht => (hNear t).mono fun s hs => ?_
      exact fun hsP => ht (hs.mp hsP)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (hNear t).mono fun s hs => hs.mpr ht
  have hStart : P ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    change HasSupportedHeightGermExtension O m L (linearHeightMap (A 0).toContinuousLinearMap)
    rw [hA₀]
    refine ⟨∅, OpenPartialHomeomorph.refl _, isCompact_empty, empty_subset _, rfl, rfl,
      contMDiff_id, contMDiff_id, fun _ _ => rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
    exact Eventually.of_forall fun z => Prod.ext rfl (ContinuousLinearMap.id_apply _).symm
  have hAll := hClopen.eq_univ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, hStart⟩
  exact show (⟨1, right_mem_Icc.mpr zero_le_one⟩ : I) ∈ {t : I | P t} from hAll.symm ▸ mem_univ _

set_option maxHeartbeats 7100000 in
/-- Extend a smooth height chart germ by localizing its linear and
normalized nonlinear parts. The chosen transverse subspace is
preserved by the extension. -/
theorem exists_supported_height_germ_extension_of_linear_path
    (G : ℝ × V → ℝ × V) {O : Set (ℝ × V)} (hO : IsOpen O) {m : ℝ} (hm : (m, (0 : V)) ∈ O)
    (hG : ContDiffOn ℝ ∞ G O)
    (hHeight : ∀ z ∈ O, (G z).1 = z.1) (hAxis : ∀ᶠ t in 𝓝 m, G (t, 0) = (t, 0))
    (L : Submodule ℝ V) (hL : ∀ z ∈ O, z.2 ∈ L → (G z).2 ∈ L)
    (A : ℝ → V ≃L[ℝ] V) (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (hA₀ : (A 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ V)
    (hPlane : ∀ t v, A t v ∈ L ↔ v ∈ L)
    (hDG : fderiv ℝ (fun w : V => (G (m, w)).2) 0 = (A 1).toContinuousLinearMap) :
    HasSupportedHeightGermExtension O m L G := by
  let R := linearHeightMap (A 1).symm.toContinuousLinearMap
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk ((A 1).symm.toContinuousLinearMap.contDiff.comp contDiff_snd)
  let U := O ∩ R ⁻¹' O
  have hU : IsOpen U := hO.inter (hO.preimage hR.continuous)
  have hmU : (m, (0 : V)) ∈ U := ⟨hm, show R (m, 0) ∈ O by simpa [R, linearHeightMap] using hm⟩
  let Δ (z : ℝ × V) := (G (R z)).2 - z.2
  have hΔ : ContDiffOn ℝ ∞ Δ U :=
    (contDiff_snd.comp_contDiffOn (hG.comp hR.contDiffOn inter_subset_right)).sub contDiff_snd.contDiffOn
  have hΔAxis : ∀ᶠ t in 𝓝 m, Δ (t, 0) = 0 := by
    filter_upwards [hAxis] with t ht
    have he : R (t, (0 : V)) = (t, 0) := Prod.ext rfl ((A 1).symm.map_zero)
    simp [Δ, he, ht]
  have hΔPlane (z : ℝ × V) (hz : z ∈ U) (he : z.2 ∈ L) : Δ z ∈ L := by
    have hRz : (R z).2 ∈ L := (hPlane 1 ((A 1).symm z.2)).mp (by simpa using he)
    exact L.sub_mem (hL _ hz.2 hRz) he
  have hΔD : fderiv ℝ (fun w : V => Δ (m, w)) 0 = 0 := by
    have hGAt : DifferentiableAt ℝ (fun w : V => (G (m, w)).2) 0 := by
      have hZ : ContDiff ℝ ∞ (fun w : V => (m, w)) := contDiff_const.prodMk contDiff_id
      exact ((contDiff_snd.contDiffAt.comp 0 ((hG.contDiffAt (hO.mem_nhds hm)).comp 0
        hZ.contDiffAt))).differentiableAt (by simp)
    have hGAt' : HasFDerivAt (fun w : V => (G (m, w)).2) ((A 1).toContinuousLinearMap)
        ((A 1).symm.toContinuousLinearMap 0) := by
      rw [map_zero, ← hDG]
      exact hGAt.hasFDerivAt
    have hComp := hGAt'.comp 0 ((A 1).symm.toContinuousLinearMap.hasFDerivAt (x := (0 : V)))
    have he := (hComp.sub (hasFDerivAt_id (𝕜 := ℝ) (0 : V))).fderiv
    change fderiv ℝ (fun w : V => Δ (m, w)) 0 = _ at he
    rw [he]
    apply ContinuousLinearMap.ext
    intro v
    change (A 1) ((A 1).symm v) - v = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, sub_self]
  obtain ⟨K, T, hK, hKU, hTs, hTt, hT, hTi, hOff, hTG, hTh, hTa, hTp⟩ :=
    exists_supported_nearIdentity_height_diffeomorphism Δ hU hmU hΔ hΔAxis hΔD L hΔPlane
  have hNonlinear : HasSupportedHeightGermExtension O m L (fun z => (z.1, z.2 + Δ z)) :=
    ⟨K, T, hK, hKU.trans inter_subset_left, hTs, hTt, hT, hTi, hOff, hTG, hTh, hTa, hTp⟩
  have hLinear := exists_supported_linear_height_germ_of_path hO hm L A hA hA₀ hPlane
  obtain ⟨K', T', hK', hK'O, hT's, hT't, hT', hT'i, hOff', hTG', hT'h, hT'a, hT'p⟩ :=
    hNonlinear.comp hLinear
  refine ⟨K', T', hK', hK'O, hT's, hT't, hT', hT'i, hOff', hTG'.trans ?_, hT'h, hT'a, hT'p⟩
  filter_upwards [hO.eventually_mem hm] with z hz
  have he : R (linearHeightMap (A 1).toContinuousLinearMap z) = z :=
    Prod.ext rfl ((A 1).symm_apply_apply z.2)
  refine Prod.ext (hHeight z hz).symm ?_
  change A 1 z.2 + ((G (R (linearHeightMap (A 1).toContinuousLinearMap z))).2 - A 1 z.2) = (G z).2
  rw [he, add_sub_cancel]


end

end Uniruledness.AbelianCover
