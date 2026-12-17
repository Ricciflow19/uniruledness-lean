import Uniruledness.AbelianCover.RegularBandFlow
import Uniruledness.AbelianCover.OpenOverlapManifold

/-! Two copies of a thickened compact regular-ended height
band glue to a compact smooth manifold by reflection in
the regular end collars. -/

namespace Uniruledness.AbelianCover

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

universe u

variable {D M : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 11000000 in
/-- A thickened compact height band with regular end collars
embeds as an open submanifold of a compact smooth double. -/
theorem exists_compact_double_of_regular_ended_height_band
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    {a b ε : ℝ} (hε : 0 < ε) (hSep : a + ε ≤ b - ε)
    (hK : IsCompact (f ⁻¹' Icc (a - ε) (b + ε)))
    (hReg : ∀ x, f x ∈ Icc (a - ε) (a + ε) ∪ Icc (b - ε) (b + ε) →
      mfderiv (Model D) R f x ≠ 0) :
    let V : Opens M := ⟨f ⁻¹' Ioo (a - ε) (b + ε), isOpen_Ioo.preimage hf.continuous⟩
    ∃ e : OpenPartialHomeomorph V V,
      letI := openOverlapChartedSpace (E := D) e
      CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      IsManifold (Model D) ∞ (OpenOverlapGlue e) ∧
      ContMDiff (Model D) (Model D) ∞ (openOverlapGlueInl e) := by
  classical
  let V : Opens M := ⟨f ⁻¹' Ioo (a - ε) (b + ε), isOpen_Ioo.preimage hf.continuous⟩
  let L := Ioo (a - ε) (a + ε)
  let U := Ioo (b - ε) (b + ε)
  let K := f ⁻¹' (Icc (a - ε) (a + ε) ∪ Icc (b - ε) (b + ε))
  have hKC : IsCompact K := hK.of_isClosed_subset
    ((isClosed_Icc.union isClosed_Icc).preimage hf.continuous) (by
      intro x hx
      rcases hx with hl | hu
      · exact ⟨hl.1, by linarith [hl.2]⟩
      · exact ⟨by linarith [hu.1], hu.2⟩)
  obtain ⟨C, W, hC, hOff, hW, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf hKC isClosed_empty (empty_subset K)
      isOpen_empty (empty_subset _) hReg (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hC hOff
  let h (x : V) := f x.val
  have hh : ContMDiff (Model D) R ∞ h := hf.comp contMDiff_subtype_val
  have hv (x : V) : h x ∈ Ioo (a - ε) (b + ε) := x.property
  let S := h ⁻¹' L
  let T := h ⁻¹' U
  let O := S ∪ T
  have hS : IsOpen S := isOpen_Ioo.preimage hh.continuous
  have hT : IsOpen T := isOpen_Ioo.preimage hh.continuous
  have hDis : Disjoint S T := disjoint_left.mpr fun x hx hy =>
    (show h x < a + ε from hx.2).not_ge ((show b - ε < h x from hy.1).le.trans' hSep)
  let r (k : ℝ) (x : V) := Φ (x.val, 2 * k - h x - h x)
  have hr (k : ℝ) : ContMDiff (Model D) (Model D) ∞ (r k) :=
    hΦ.comp (contMDiff_subtype_val.prodMk ((contMDiff_const.sub hh).sub hh))
  have hReflect {x : V} {k : ℝ} (hx : h x ∈ Ioo (k - ε) (k + ε))
      (hk : ∀ y, f y ∈ Ioo (k - ε) (k + ε) → y ∈ K) :
      f (r k x) = 2 * k - h x := by
    apply regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow (fun y hy => hUnit y (hk y hy))
      x.val hx
    · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rfl
  have hRLeft (x : V) (hx : x ∈ S) : f (r a x) = 2 * a - h x :=
    hReflect hx (fun y hy => Or.inl (Ioo_subset_Icc_self hy))
  have hRRight (x : V) (hx : x ∈ T) : f (r b x) = 2 * b - h x :=
    hReflect hx (fun y hy => Or.inr (Ioo_subset_Icc_self hy))
  have hLeftV (x : V) (hx : x ∈ S) : r a x ∈ V := by
    change f (r a x) ∈ Ioo (a - ε) (b + ε)
    rw [hRLeft x hx]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hRightV (x : V) (hx : x ∈ T) : r b x ∈ V := by
    change f (r b x) ∈ Ioo (a - ε) (b + ε)
    rw [hRRight x hx]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  let Rf (x : V) : V :=
    if hx : x ∈ S then ⟨r a x, hLeftV x hx⟩
    else if hy : x ∈ T then ⟨r b x, hRightV x hy⟩ else x
  have hLx (x : V) (hx : x ∈ S) : (Rf x).val = r a x := by
    simp only [Rf, dite_eq_left hx]
  have hRx (x : V) (hx : x ∈ T) : (Rf x).val = r b x := by
    simp only [Rf, dite_eq_right (fun h => disjoint_left.mp hDis h hx), dite_eq_left hx]
  have hLS (x : V) (hx : x ∈ S) : Rf x ∈ S := by
    change f (Rf x).val ∈ L
    rw [hLx x hx, hRLeft x hx]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hRT (x : V) (hx : x ∈ T) : Rf x ∈ T := by
    change f (Rf x).val ∈ U
    rw [hRx x hx, hRRight x hx]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hInv (x : V) (hx : x ∈ O) : Rf (Rf x) = x := by
    apply Subtype.ext
    rcases hx with hx | hx
    · rw [hLx (Rf x) (hLS x hx)]
      have hVal := hLx x hx
      have hHeight : h (Rf x) = 2 * a - h x := (congrArg f hVal).trans (hRLeft x hx)
      change Φ ((Rf x).val, 2 * a - h (Rf x) - h (Rf x)) = x.val
      rw [hVal, hHeight]
      change Φ (Φ (x.val, 2 * a - h x - h x), _) = x.val
      rw [← hAdd, show (2 * a - h x - h x) + (2 * a - (2 * a - h x) - (2 * a - h x)) = 0 by ring, hZero]
    · rw [hRx (Rf x) (hRT x hx)]
      have hVal := hRx x hx
      have hHeight : h (Rf x) = 2 * b - h x := (congrArg f hVal).trans (hRRight x hx)
      change Φ ((Rf x).val, 2 * b - h (Rf x) - h (Rf x)) = x.val
      rw [hVal, hHeight]
      change Φ (Φ (x.val, 2 * b - h x - h x), _) = x.val
      rw [← hAdd, show (2 * b - h x - h x) + (2 * b - (2 * b - h x) - (2 * b - h x)) = 0 by ring, hZero]
  have hSmooth : ContMDiffOn (Model D) (Model D) ∞ Rf O := by
    apply ContMDiffOn.union_of_isOpen _ _ hS hT
    · intro x hx
      apply (ContMDiffWithinAt.subtypeVal_comp_iff V Rf S x).mp
      exact ((hr a).contMDiffOn x hx).congr hLx (hLx x hx)
    · intro x hx
      apply (ContMDiffWithinAt.subtypeVal_comp_iff V Rf T x).mp
      exact ((hr b).contMDiffOn x hx).congr hRx (hRx x hx)
  have hSelf : MapsTo Rf O O := fun x hx => hx.elim (fun h => Or.inl (hLS x h)) (fun h => Or.inr (hRT x h))
  let e : OpenPartialHomeomorph V V :=
    { toFun := Rf
      invFun := Rf
      source := O
      target := O
      map_source' := hSelf
      map_target' := hSelf
      left_inv' := hInv
      right_inv' := hInv
      open_source := hS.union hT
      open_target := hS.union hT
      continuousOn_toFun := hSmooth.continuousOn
      continuousOn_invFun := hSmooth.continuousOn }
  let G (k : ℝ) : Set (V × V) :=
    {z | h z.1 + h z.2 = 2 * k} ∩ {z | r k z.1 = z.2.val}
  have hG (k : ℝ) : IsClosed (G k) :=
    (isClosed_eq ((hh.continuous.comp continuous_fst).add (hh.continuous.comp continuous_snd))
      continuous_const).inter (isClosed_eq ((hr k).continuous.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd))
  have hGraph : {z : V × V | z.1 ∈ e.source ∧ e z.1 = z.2} = G a ∪ G b := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, heq⟩
      have hy : y = Rf x := heq.symm
      subst y
      rcases hx with hx | hx
      · exact Or.inl ⟨by change h x + f (Rf x).val = _; rw [hLx x hx, hRLeft x hx]; ring,
          (hLx x hx).symm⟩
      · exact Or.inr ⟨by change h x + f (Rf x).val = _; rw [hRx x hx, hRRight x hx]; ring,
          (hRx x hx).symm⟩
    · rintro (⟨hHt, hPt⟩ | ⟨hHt, hPt⟩)
      · have hx : x ∈ S := ⟨(hv x).1, by
          change h x + h y = 2 * a at hHt
          linarith [(hv y).1]⟩
        exact ⟨Or.inl hx, Subtype.ext ((hLx x hx).trans hPt)⟩
      · have hx : x ∈ T := ⟨by
          change h x + h y = 2 * b at hHt
          linarith [(hv y).2], (hv x).2⟩
        exact ⟨Or.inr hx, Subtype.ext ((hRx x hx).trans hPt)⟩
  let B := h ⁻¹' Icc a b
  have hBC : IsCompact B := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have hIm : Subtype.val '' B = f ⁻¹' Icc a b := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, hx, rfl⟩
    rw [hIm]
    exact hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hCover (x : V) (hx : x ∉ B) : x ∈ O ∧ Rf x ∈ B := by
    change ¬ (a ≤ h x ∧ h x ≤ b) at hx
    rcases not_and_or.mp hx with hl | hu
    · have hxa : h x < a := lt_of_not_ge hl
      have hxS : x ∈ S := ⟨(hv x).1, by linarith⟩
      refine ⟨Or.inl hxS, ?_⟩
      change f (Rf x).val ∈ Icc a b
      rw [hLx x hxS, hRLeft x hxS]
      exact ⟨by linarith, by linarith [(hv x).1]⟩
    · have hxb : b < h x := lt_of_not_ge hu
      have hxT : x ∈ T := ⟨by linarith, (hv x).2⟩
      refine ⟨Or.inr hxT, ?_⟩
      change f (Rf x).val ∈ Icc a b
      rw [hRx x hxT, hRRight x hxT]
      exact ⟨by linarith [(hv x).2], by linarith⟩
  exact ⟨e, openOverlapGlue_compactSpace e hBC hBC hCover hCover,
    openOverlapGlue_t2Space (hGraph.symm ▸ (hG a).union (hG b)),
    openOverlapGlue_isManifold e hSmooth hSmooth,
    (openOverlapGlue_contMDiff_inclusions e hSmooth hSmooth).1⟩

end

end Uniruledness.AbelianCover
