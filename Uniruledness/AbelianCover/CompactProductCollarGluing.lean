import Uniruledness.AbelianCover.HalfSpaceCollarReflection
import Uniruledness.AbelianCover.SmoothProductCollarRestriction
import Uniruledness.AbelianCover.HalfSpaceCollarInterior
import Uniruledness.AbelianCover.OpenOverlapBoundary

/-!
# Compact Hausdorff smooth gluing across two product collars

Remove only the common zero sections, then identify the positive open
strips by reflection of collar time. The graph is closed because it
extends across a compact closed strip and the two endpoint graphs
disappear in the punctured pieces.
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev H1 := 𝓡∂ 1

variable {E F H K P M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace K P] [ChartedSpace H M] [ChartedSpace H N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {V₀ V₁ : Opens HalfLine} {U₀ : Opens M} {U₁ : Opens N}

theorem smoothHalfSpaceCollarStrip_mem_iff
    (D : (P × V₀) ≃ₘ^∞⟮J.prod H1, I⟯ U₀) (p : P × V₀) (S : Set ℝ) :
    (D p).val ∈ smoothHalfSpaceCollarStrip D S ↔ p.2.val.val 0 ∈ S := by
  constructor
  · rintro ⟨y, ⟨q, hq, rfl⟩, hEq⟩
    have he : D q = D p := Subtype.ext hEq
    rwa [D.injective he] at hq
  · intro h
    exact ⟨D p, ⟨p, h, rfl⟩, rfl⟩

private theorem compact_compl_collar_strip_in_open [CompactSpace M]
    (D : (P × V₀) ≃ₘ^∞⟮J.prod H1, I⟯ U₀) (A : Opens M)
    (hA : ∀ x : M, x ∈ A ↔ x ∉ smoothHalfSpaceCollarStrip D {0})
    (c : ℝ) (hc : 0 < c) :
    IsCompact {x : A | x.val ∉ smoothHalfSpaceCollarStrip D (Iio c)} := by
  let C := (smoothHalfSpaceCollarStrip D (Iio c))ᶜ
  have hC : IsCompact C := (isOpen_smoothHalfSpaceCollarStrip D isOpen_Iio).isClosed_compl.isCompact
  have hCA : C ⊆ A := by
    intro x hx
    apply (hA x).mpr
    intro h
    apply hx
    obtain ⟨y, ⟨p, hp, rfl⟩, rfl⟩ := h
    exact (smoothHalfSpaceCollarStrip_mem_iff D p _).mpr ((mem_singleton_iff.mp hp).symm ▸ hc)
  have hImage : Subtype.val '' {x : A | x.val ∉ smoothHalfSpaceCollarStrip D (Iio c)} = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hCA hx⟩, hx, rfl⟩
  exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (hImage.symm ▸ hC)

set_option maxHeartbeats 35000000 in
/-- Gluing two compact pieces along reflected smooth positive product
collars produces a compact Hausdorff space with a smooth open overlap.
The source pieces omit precisely their chosen zero collar sections. -/
theorem exists_compact_productCollar_gluing_with_parametrization
    [CompactSpace P] [Nonempty P] [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N]
    (D₀ : (P × V₀) ≃ₘ^∞⟮J.prod H1, I⟯ U₀) (D₁ : (P × V₁) ≃ₘ^∞⟮J.prod H1, I⟯ U₁)
    (r : ℝ) (hr : 0 < r)
    (hV₀ : ∀ x : HalfLine, x.val 0 ≤ r → x ∈ V₀)
    (hV₁ : ∀ x : HalfLine, x.val 0 ≤ r → x ∈ V₁)
    (A : Opens M) (B : Opens N)
    (hA : ∀ x : M, x ∈ A ↔ x ∉ smoothHalfSpaceCollarStrip D₀ {0})
    (hB : ∀ y : N, y ∈ B ↔ y ∉ smoothHalfSpaceCollarStrip D₁ {0}) :
    ∃ e : OpenPartialHomeomorph A B,
      CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      ∃ f : P × positiveHalfCollarInterval r → A, Continuous f ∧ range f = e.source := by
  let S := positiveHalfCollarInterval r
  have hS₀ : S ≤ V₀ := fun x hx => hV₀ x (show 0 < x.val 0 ∧ x.val 0 < r from hx).2.le
  have hS₁ : S ≤ V₁ := fun x hx => hV₁ x (show 0 < x.val 0 ∧ x.val 0 < r from hx).2.le
  let Dm := restrictSmoothProductCollar D₀ S hS₀
  let Dn := restrictSmoothProductCollar D₁ S hS₁
  let R : (P × S) ≃ₘ^∞⟮J.prod H1, J.prod H1⟯ (P × S) :=
    { toEquiv := (Equiv.refl P).prodCongr (positiveHalfCollarReflectionDiffeomorph r).toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk ((positiveHalfCollarReflection_contMDiff r).comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk ((positiveHalfCollarReflection_contMDiff r).comp contMDiff_snd) }
  let f₀ (p : P × S) : M := (Dm p).val
  let g₀ (p : P × S) : N := (Dn (R p)).val
  have hf₀ : IsLocalDiffeomorph (J.prod H1) I ∞ f₀ := isLocalDiffeomorph_inclusion_comp_diffeomorph _ Dm
  have hg₀ : IsLocalDiffeomorph (J.prod H1) I ∞ g₀ :=
    fun p => (R.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_inclusion_comp_diffeomorph _ Dn (R p))
  have hRtime (p : P × S) : (R p).2.val.val 0 = r - p.2.val.val 0 :=
    positiveHalfCollarReflection_time r p.2
  have hFm (p : P × S) : f₀ p = (D₀ (p.1, Opens.inclusion hS₀ p.2)).val := rfl
  have hGn (p : P × S) : g₀ p = (D₁ (p.1, Opens.inclusion hS₁ (R p).2)).val := rfl
  have hfMem (p : P × S) : f₀ p ∈ A := by
    apply (hA _).mpr
    intro h
    rw [hFm, smoothHalfSpaceCollarStrip_mem_iff, mem_singleton_iff] at h
    have hp : 0 < p.2.val.val 0 := p.2.property.1
    exact (ne_of_gt hp) h
  have hgMem (p : P × S) : g₀ p ∈ B := by
    apply (hB _).mpr
    intro h
    rw [hGn, smoothHalfSpaceCollarStrip_mem_iff, mem_singleton_iff] at h
    have hp : 0 < (R p).2.val.val 0 := (R p).2.property.1
    exact (ne_of_gt hp) h
  let f (p : P × S) : A := ⟨f₀ p, hfMem p⟩
  let g (p : P × S) : B := ⟨g₀ p, hgMem p⟩
  have hf : IsLocalDiffeomorph (J.prod H1) I ∞ f := isLocalDiffeomorph_to_opens hf₀ A hfMem
  have hg : IsLocalDiffeomorph (J.prod H1) I ∞ g := isLocalDiffeomorph_to_opens hg₀ B hgMem
  have hfInj : Injective f := fun _ _ h => Dm.injective (Subtype.ext (congrArg (Subtype.val : A → M) h))
  have hgInj : Injective g := fun _ _ h => R.injective (Dn.injective (Subtype.ext (congrArg (Subtype.val : B → N) h)))
  let s₀ : S := ⟨⟨EuclideanSpace.single 0 (r / 2), by simpa using (half_pos hr).le⟩, by
    change 0 < EuclideanSpace.single 0 (r / 2) 0 ∧ EuclideanSpace.single 0 (r / 2) 0 < r
    simpa using (show 0 < r / 2 ∧ r / 2 < r from ⟨by linarith, by linarith⟩)⟩
  letI : Nonempty (P × S) := ⟨(Classical.choice inferInstance, s₀)⟩
  obtain ⟨e, hSource, hTarget, hApply, he, hei⟩ := exists_smooth_openOverlap_of_common_parametrization I
    (J.prod H1) f g hfInj hgInj hf hg
  have hGraph (x : A) (y : B) : x ∈ e.source ∧ e x = y ↔ ∃ p : P × S, f p = x ∧ g p = y := by
    constructor
    · rintro ⟨hx, hy⟩
      rw [hSource] at hx
      obtain ⟨p, rfl⟩ := hx
      exact ⟨p, rfl, (hApply p).2.symm.trans hy⟩
    · rintro ⟨p, rfl, rfl⟩
      exact hApply p
  let T := Icc (0 : ℝ) r
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let time₀ (t : T) : V₀ :=
    ⟨⟨EuclideanSpace.single 0 t.val, by simpa using t.property.1⟩, hV₀ _ (by simpa using t.property.2)⟩
  let time₁ (t : T) : V₁ :=
    ⟨⟨EuclideanSpace.single 0 (r - t.val), by simpa using (sub_nonneg.mpr t.property.2)⟩,
      hV₁ _ (by simpa using (show r - t.val ≤ r from by linarith [t.property.1]))⟩
  have ht₀ (t : T) : (time₀ t).val.val 0 = t.val := by simp [time₀]
  have ht₁ (t : T) : (time₁ t).val.val 0 = r - t.val := by simp [time₁]
  let graph (z : P × T) : M × N := ((D₀ (z.1, time₀ z.2)).val, (D₁ (z.1, time₁ z.2)).val)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hL (t : ℝ) : L t = EuclideanSpace.single 0 t := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp [L]
  have hTime₀ : Continuous time₀ := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    change Continuous (fun t : T => EuclideanSpace.single 0 t.val)
    exact (L.continuous.comp continuous_subtype_val).congr (fun t => hL t.val)
  have hTime₁ : Continuous time₁ := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    change Continuous (fun t : T => EuclideanSpace.single 0 (r - t.val))
    exact (L.continuous.comp (continuous_const.sub continuous_subtype_val)).congr (fun t => hL (r - t.val))
  have hCont : Continuous graph :=
    (continuous_subtype_val.comp (D₀.continuous.comp (continuous_fst.prodMk (hTime₀.comp continuous_snd)))).prodMk
      (continuous_subtype_val.comp (D₁.continuous.comp (continuous_fst.prodMk (hTime₁.comp continuous_snd))))
  have hClosed : IsClosed (range graph) := (isCompact_range hCont).isClosed
  let inc (z : A × B) : M × N := (z.1.val, z.2.val)
  have hInc : Continuous inc :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hGraphClosed : IsClosed {z : A × B | z.1 ∈ e.source ∧ e z.1 = z.2} := by
    have hEq : {z : A × B | z.1 ∈ e.source ∧ e z.1 = z.2} = inc ⁻¹' range graph := by
      ext z
      constructor
      · intro hz
        obtain ⟨p, hp, hq⟩ := (hGraph z.1 z.2).mp hz
        let t : T := ⟨p.2.val.val 0, p.2.property.1.le, p.2.property.2.le⟩
        have h₀ : time₀ t = Opens.inclusion hS₀ p.2 := by
          apply Subtype.ext
          apply Subtype.ext
          ext j
          have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          subst j
          exact ht₀ t
        have h₁ : time₁ t = Opens.inclusion hS₁ (R p).2 := by
          apply Subtype.ext
          apply Subtype.ext
          ext j
          have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          subst j
          change (time₁ t).val.val 0 = (R p).2.val.val 0
          rw [ht₁, hRtime]
        refine ⟨(p.1, t), Prod.ext ?_ ?_⟩
        · change (D₀ (p.1, time₀ t)).val = z.1.val
          rw [h₀, ← hFm p]
          exact congrArg Subtype.val hp
        · change (D₁ (p.1, time₁ t)).val = z.2.val
          rw [h₁, ← hGn p]
          exact congrArg Subtype.val hq
      · rintro ⟨⟨p, t⟩, hz⟩
        have hLeft : (D₀ (p, time₀ t)).val = z.1.val := congrArg Prod.fst hz
        have hRight : (D₁ (p, time₁ t)).val = z.2.val := congrArg Prod.snd hz
        have htP : 0 < t.val := by
          by_contra h
          have ht : t.val = 0 := le_antisymm (le_of_not_gt h) t.property.1
          exact (hA _).mp z.1.property (hLeft ▸ (smoothHalfSpaceCollarStrip_mem_iff D₀ (p, time₀ t) {0}).mpr
            (by rw [mem_singleton_iff, ht₀, ht]))
        have htR : t.val < r := by
          by_contra h
          have ht : t.val = r := le_antisymm t.property.2 (le_of_not_gt h)
          exact (hB _).mp z.2.property (hRight ▸ (smoothHalfSpaceCollarStrip_mem_iff D₁ (p, time₁ t) {0}).mpr
            (by rw [mem_singleton_iff, ht₁, ht, sub_self]))
        let q : P × S := (p, ⟨(time₀ t).val, by change 0 < (time₀ t).val.val 0 ∧ (time₀ t).val.val 0 < r; rw [ht₀]; exact ⟨htP, htR⟩⟩)
        have hq₀ : Opens.inclusion hS₀ q.2 = time₀ t := Subtype.ext rfl
        have hq₁ : Opens.inclusion hS₁ (R q).2 = time₁ t := by
          apply Subtype.ext
          apply Subtype.ext
          ext j
          have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          subst j
          change (R q).2.val.val 0 = (time₁ t).val.val 0
          rw [hRtime, ht₁]
          exact congrArg (fun s : ℝ => r - s) (ht₀ t)
        apply (hGraph z.1 z.2).mpr
        refine ⟨q, Subtype.ext ?_, Subtype.ext ?_⟩
        · change f₀ q = z.1.val
          rw [hFm, hq₀]
          exact hLeft
        · change g₀ q = z.2.val
          rw [hGn, hq₁]
          exact hRight
    rw [hEq]
    exact hClosed.preimage hInc
  let C₀ := {x : A | x.val ∉ smoothHalfSpaceCollarStrip D₀ (Iio (r / 2))}
  let C₁ := {x : B | x.val ∉ smoothHalfSpaceCollarStrip D₁ (Iio (r / 2))}
  have hC₀ : IsCompact C₀ := compact_compl_collar_strip_in_open D₀ A hA _ (half_pos hr)
  have hC₁ : IsCompact C₁ := compact_compl_collar_strip_in_open D₁ B hB _ (half_pos hr)
  have hLeft (x : A) (hx : x ∉ C₀) : x ∈ e.source ∧ e x ∈ C₁ := by
    obtain ⟨y, ⟨p, hp, rfl⟩, hY⟩ := not_not.mp hx
    have hp₀ : 0 < p.2.val.val 0 := by
      by_contra h
      have ht : p.2.val.val 0 = 0 := le_antisymm (le_of_not_gt h) p.2.val.property
      exact (hA _).mp x.property (hY ▸ (smoothHalfSpaceCollarStrip_mem_iff D₀ p {0}).mpr ht)
    let q : P × S := (p.1, ⟨p.2.val, ⟨hp₀, (show p.2.val.val 0 < r / 2 from hp).trans (by linarith)⟩⟩)
    have hfq : f q = x := by
      apply Subtype.ext
      change f₀ q = x.val
      rw [hFm]
      exact hY
    rw [← hfq]
    refine ⟨(hApply q).1, ?_⟩
    rw [(hApply q).2]
    change g₀ q ∉ smoothHalfSpaceCollarStrip D₁ (Iio (r / 2))
    rw [hGn, smoothHalfSpaceCollarStrip_mem_iff]
    change ¬(R q).2.val.val 0 < r / 2
    rw [hRtime]
    have hq : q.2.val.val 0 < r / 2 := hp
    linarith
  have hRight (y : B) (hy : y ∉ C₁) : y ∈ e.target ∧ e.symm y ∈ C₀ := by
    obtain ⟨z, ⟨p, hp, rfl⟩, hZ⟩ := not_not.mp hy
    have hp₁ : 0 < p.2.val.val 0 := by
      by_contra h
      have ht : p.2.val.val 0 = 0 := le_antisymm (le_of_not_gt h) p.2.val.property
      exact (hB _).mp y.property (hZ ▸ (smoothHalfSpaceCollarStrip_mem_iff D₁ p {0}).mpr ht)
    let v : S := ⟨p.2.val, ⟨hp₁, (show p.2.val.val 0 < r / 2 from hp).trans (by linarith)⟩⟩
    let q : P × S := (p.1, positiveHalfCollarReflection r v)
    have hRv : (R q).2 = v := positiveHalfCollarReflection_involutive r v
    have hgq : g q = y := by
      apply Subtype.ext
      change g₀ q = y.val
      rw [hGn, hRv]
      exact hZ
    rw [← hgq]
    have hSrc := (hApply q).1
    have hEq := (hApply q).2
    refine ⟨hEq ▸ e.map_source hSrc, ?_⟩
    rw [← hEq, e.left_inv hSrc]
    change f₀ q ∉ smoothHalfSpaceCollarStrip D₀ (Iio (r / 2))
    rw [hFm, smoothHalfSpaceCollarStrip_mem_iff]
    change ¬(positiveHalfCollarReflection r v).val.val 0 < r / 2
    rw [positiveHalfCollarReflection_time]
    have hv : v.val.val 0 < r / 2 := hp
    linarith
  exact ⟨e, openOverlapGlue_compactSpace e hC₀ hC₁ hLeft hRight,
    openOverlapGlue_t2Space hGraphClosed, he, hei, f, continuous_iff_continuousAt.mpr (fun x => (hf x).contMDiffAt.continuousAt), hSource.symm⟩

/-- Compact smooth product-collar gluing with the original public
conclusion, obtained from the parametrized overlap construction. -/
theorem exists_compact_productCollar_gluing
    [CompactSpace P] [Nonempty P] [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N]
    (D₀ : (P × V₀) ≃ₘ^∞⟮J.prod H1, I⟯ U₀) (D₁ : (P × V₁) ≃ₘ^∞⟮J.prod H1, I⟯ U₁)
    (r : ℝ) (hr : 0 < r)
    (hV₀ : ∀ x : HalfLine, x.val 0 ≤ r → x ∈ V₀)
    (hV₁ : ∀ x : HalfLine, x.val 0 ≤ r → x ∈ V₁)
    (A : Opens M) (B : Opens N)
    (hA : ∀ x : M, x ∈ A ↔ x ∉ smoothHalfSpaceCollarStrip D₀ {0})
    (hB : ∀ y : N, y ∈ B ↔ y ∉ smoothHalfSpaceCollarStrip D₁ {0}) :
    ∃ e : OpenPartialHomeomorph A B,
      CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target := by
  obtain ⟨e,hC,hT,hE,hEi,_⟩ := exists_compact_productCollar_gluing_with_parametrization
    D₀ D₁ r hr hV₀ hV₁ A B hA hB
  exact ⟨e,hC,hT,hE,hEi⟩

end

end Uniruledness.AbelianCover
