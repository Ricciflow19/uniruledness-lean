import Uniruledness.AbelianCover.CutoffAffineRelativeEmbedding
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Basic

/-! Smooth and then embed a compact coordinate domain relative
to a closed part, avoiding a smooth obstacle by general position. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D D' E F Y M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace D' Y] [IsManifold 𝓘(ℝ, D') ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

set_option maxHeartbeats 12000000 in
/-- A continuous Euclidean lift of a compact coordinate domain,
already smooth and embedded near a specified closed subset,
admits a relative homotopy through the submersion neighborhood
to a smooth immersed embedding avoiding an obstacle off the
specified closed subset. A marked compact part stays in
a chosen open target region in the resulting embedding. -/
theorem exists_relative_coordinateDomain_immersed_embedding_in_open_region
    {U : Set E} (hU : IsOpen U) {r : E → M}
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (h : C(D, E)) {K L O : Set D} (hK : IsCompact K) (hL : IsClosed L) (hLK : L ⊆ K)
    (hO : IsOpen O) (hLO : L ⊆ O) (hSmooth : ContDiffOn ℝ ∞ h O) (hRange : MapsTo h K U)
    {k : Y → E} (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, E) ∞ k) (hkU : MapsTo k univ U)
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F)
    (hBaseInj : InjOn (r ∘ h) L)
    (hBaseImm : ∀ x ∈ L, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x))
    {B₀ : Set D} (hB₀ : IsCompact B₀) (hB₀K : B₀ ⊆ K)
    {Utarget : Set M} (hUtarget : IsOpen Utarget) (hRegion : MapsTo (r ∘ h) B₀ Utarget) :
    let f : C(K, M) := ⟨fun x => r (h x.val),
      hr.continuousOn.comp_continuous (h.continuous.comp continuous_subtype_val) (fun x => hRange x.property)⟩
    ∃ g : D → M, ∃ hg : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g K,
      IsClosedEmbedding (fun x : K => g x.val) ∧
      (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧
      Disjoint (g '' (K \ L)) (range (r ∘ k)) ∧ MapsTo g B₀ Utarget ∧
      f.HomotopicRel ⟨fun x => g x.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' L) := by
  let f : C(K, M) := ⟨fun x => r (h x.val),
    hr.continuousOn.comp_continuous (h.continuous.comp continuous_subtype_val) (fun x => hRange x.property)⟩
  have hLC := hK.of_isClosed_subset hL hLK
  obtain ⟨N, hN, hLN, hNO, _⟩ := exists_open_between_and_isCompact_closure hLC hO hLO
  have hNhds : O ∈ 𝓝ˢ (closure N) :=
    mem_nhdsSet_iff_forall.mpr fun x hx => hO.mem_nhds (hNO hx)
  obtain ⟨εU, hεU, hNearU⟩ := (hK.image h.continuous).exists_thickening_subset_open hU hRange.image_subset
  let V := U ∩ r ⁻¹' Utarget
  have hV : IsOpen V := hr.continuousOn.isOpen_inter_preimage hU hUtarget
  have hRangeV : h '' B₀ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hRange (hB₀K hx), hRegion hx⟩
  obtain ⟨εV, hεV, hNearV⟩ := (hB₀.image h.continuous).exists_thickening_subset_open hV hRangeV
  let ε := min εU εV
  have hε : 0 < ε := lt_min hεU hεV
  obtain ⟨p, hp, hClose, hEq, _⟩ := h.continuous.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ => ε / 2) continuous_const (fun _ => by positivity) isClosed_closure hNhds hSmooth
  have hPEq (x : D) (hx : x ∈ L) : p x = h x := hEq (subset_closure (hLN hx))
  have hPDer (x : D) (hx : x ∈ L) :
      mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ p) x =
        mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x := by
    have he : p =ᶠ[𝓝 x] h :=
      (hN.eventually_mem (hLN hx)).mono fun _ hy => hEq (subset_closure hy)
    exact (he.fun_comp r).mfderiv_eq
  obtain ⟨w, hSupp, hw, _⟩ := hL.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  let χ (x : D) := w x ^ 2
  have hχ : ContDiff ℝ ∞ χ := hw.pow 2
  have hχW (x : D) : χ x = 0 ↔ w x = 0 := by simp [χ, pow_two, mul_eq_zero]
  have hχEq (x : D) : χ x = 0 ↔ x ∈ L := by
    rw [hχW, ← notMem_support, hSupp, notMem_compl_iff]
  have hχD (x : D) (hx : χ x = 0) : fderiv ℝ χ x = 0 := by
    have hwx : w x = 0 := (hχW x).mp hx
    have hd := ((hw.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
    change fderiv ℝ χ x = _ at hd
    simp [hd, hwx]
  have hFixedSet : K ∩ {x : D | χ x = 0} = L := by
    ext x
    exact ⟨fun hx => (hχEq x).mp hx.2, fun hx => ⟨hLK hx, (hχEq x).mpr hx⟩⟩
  have hBaseP : InjOn (r ∘ p) (K ∩ {x : D | χ x = 0}) := by
    rw [hFixedSet]
    intro x hx y hy he
    apply hBaseInj hx hy
    simpa only [Function.comp_apply, hPEq x hx, hPEq y hy] using he
  let Par := (D × ℝ) →L[ℝ] E
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let W : Par := (ContinuousLinearMap.snd ℝ D ℝ).smulRight e
  have hW : W ≠ 0 := by
    intro hw'
    have he' := DFunLike.congr_fun hw' (0, 1)
    change (1 : ℝ) • e = 0 at he'
    exact he (by simpa only [one_smul] using he')
  let : Nontrivial Par := ⟨⟨W, 0, hW⟩⟩
  obtain ⟨G, hG, hGood⟩ := exists_dense_cutoffAffine_relative_immersed_embeddings
    hU hp (s := id) contDiff_id injective_id
    (fun x => by rw [fderiv_id]; exact injective_id)
    hχ hχD hk hkU hr hSub hSelfDim hObstacleDim Module.finrank_pos hK hBaseP
    (fun x hx hZero => hPDer x ((hχEq x).mp hZero) ▸ hBaseImm x ((hχEq x).mp hZero))
  let v := cutoffAffineFeature χ (id : D → D)
  have hv := contDiff_cutoffAffineFeature hχ (contDiff_id (𝕜 := ℝ) (E := D))
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hK.image hv.continuous).isBounded
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨A, hAG, hA⟩ := hG.exists_mem_open isOpen_ball
    (show (ball (0 : Par) (ε / (2 * C))).Nonempty from ⟨0, mem_ball_self (by positivity)⟩)
  have hSmall : ‖(A : Par)‖ < ε / (2 * C) := by
    have hd : dist A (0 : D × ℝ →L[ℝ] E) < ε / (2 * C) := hA
    exact (dist_zero_right A).symm ▸ hd
  have hSize (x : K) : ‖A (v x.val)‖ < ε / 2 := by
    calc
      _ ≤ ‖A‖ * ‖v x.val‖ := A.le_opNorm _
      _ ≤ ‖A‖ * C := mul_le_mul_of_nonneg_left
        ((hB _ (mem_image_of_mem v x.property)).trans (le_max_left _ _)) A.opNorm_nonneg
      _ < ε / 2 := (lt_div_iff₀ hC).mp (by convert hSmall using 1 <;> ring)
  let Q := linearFeaturePerturbedValue p v A
  have hDelta (x : K) : ‖Q x.val - h x.val‖ < ε := by
    have hP₀ := hClose x.val
    rw [dist_eq_norm] at hP₀
    change ‖p x.val + A (v x.val) - h x.val‖ < ε
    rw [show p x.val + A (v x.val) - h x.val = (p x.val - h x.val) + A (v x.val) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith [hSize x])
  let S (q : I × K) := h q.2.val + q.1.val • (Q q.2.val - h q.2.val)
  have hQ : Continuous Q := hp.continuous.add (A.continuous.comp hv.continuous)
  have hS : Continuous S := (h.continuous.comp (continuous_subtype_val.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((hQ.sub h.continuous).comp (continuous_subtype_val.comp continuous_snd)))
  have hSDist (q : I × K) : dist (S q) (h q.2.val) < ε := by
    change dist (h q.2.val + q.1.val • (Q q.2.val - h q.2.val)) (h q.2.val) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) q.1.property.2).trans_lt (hDelta q.2)
  have hSU (q : I × K) : S q ∈ U :=
    hNearU (mem_thickening_iff.mpr ⟨h q.2.val, mem_image_of_mem h q.2.property,
      (hSDist q).trans_le (min_le_left _ _)⟩)
  have hSV (q : I × K) (hq : q.2.val ∈ B₀) : S q ∈ V :=
    hNearV (mem_thickening_iff.mpr ⟨h q.2.val, mem_image_of_mem h hq,
      (hSDist q).trans_le (min_le_right _ _)⟩)
  have hEnd (x : K) : S (1, x) = Q x.val := by
    change h x.val + (1 : ℝ) • (Q x.val - h x.val) = Q x.val
    rw [one_smul, add_sub_cancel]
  have hQU : MapsTo Q K U := fun x hx => hEnd ⟨x, hx⟩ ▸ hSU (1, ⟨x, hx⟩)
  obtain ⟨hg, hEmb, hImm, hDisj, hFix⟩ := hGood A hAG hQU
  have hActive : K ∩ {x | χ x ≠ 0} = K \ L := by
    ext x
    change (x ∈ K ∧ χ x ≠ 0) ↔ (x ∈ K ∧ x ∉ L)
    exact and_congr_right (fun _ => not_congr (hχEq x))
  have hQRegion : MapsTo (r ∘ Q) B₀ Utarget := by
    intro x hx
    change r (Q x) ∈ Utarget
    have he : S (1, ⟨x, hB₀K hx⟩) = Q x := hEnd ⟨x, hB₀K hx⟩
    rw [← he]
    exact (hSV (1, ⟨x, hB₀K hx⟩) hx).2
  refine ⟨r ∘ Q, hg, hEmb, hImm, hActive ▸ hDisj, hQRegion, ⟨{ toHomotopy := ?_, prop' := ?_ }⟩⟩
  · refine ⟨⟨r ∘ S, hr.continuousOn.comp_continuous hS hSU⟩, ?_, ?_⟩
    · intro x
      change r (h x.val + (0 : ℝ) • (Q x.val - h x.val)) = r (h x.val)
      rw [zero_smul, add_zero]
    · intro x
      exact congrArg r (hEnd x)
  · intro t x hx
    have hQfix : Q x.val = h x.val := by
      simp [Q, linearFeaturePerturbedValue, v, cutoffAffineFeature, (hχEq x.val).mpr hx, hPEq x.val hx]
    change r (h x.val + t.val • (Q x.val - h x.val)) = r (h x.val)
    rw [hQfix, sub_self, smul_zero, add_zero]

set_option maxHeartbeats 12000000 in
/-- A continuous Euclidean lift of a compact coordinate domain,
already smooth and embedded near a specified closed subset,
admits a relative homotopy through the submersion neighborhood
to a smooth immersed embedding avoiding an obstacle off the
specified closed subset. -/
theorem exists_relative_coordinateDomain_immersed_embedding_homotopic
    {U : Set E} (hU : IsOpen U) {r : E → M}
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (h : C(D, E)) {K L O : Set D} (hK : IsCompact K) (hL : IsClosed L) (hLK : L ⊆ K)
    (hO : IsOpen O) (hLO : L ⊆ O) (hSmooth : ContDiffOn ℝ ∞ h O) (hRange : MapsTo h K U)
    {k : Y → E} (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, E) ∞ k) (hkU : MapsTo k univ U)
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F)
    (hBaseInj : InjOn (r ∘ h) L)
    (hBaseImm : ∀ x ∈ L, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x)) :
    let f : C(K, M) := ⟨fun x => r (h x.val),
      hr.continuousOn.comp_continuous (h.continuous.comp continuous_subtype_val) (fun x => hRange x.property)⟩
    ∃ g : D → M, ∃ hg : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g K,
      IsClosedEmbedding (fun x : K => g x.val) ∧
      (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧
      Disjoint (g '' (K \ L)) (range (r ∘ k)) ∧
      f.HomotopicRel ⟨fun x => g x.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' L) := by
  obtain ⟨g, hg, hEmb, hImm, hDisj, _, hHom⟩ :=
    exists_relative_coordinateDomain_immersed_embedding_in_open_region hU hr hSub h hK hL hLK
      hO hLO hSmooth hRange hk hkU hSelfDim hObstacleDim hBaseInj hBaseImm
      isCompact_empty (empty_subset K) isOpen_univ (fun _ hx => hx.elim)
  exact ⟨g, hg, hEmb, hImm, hDisj, hHom⟩

end

end Uniruledness.AbelianCover
