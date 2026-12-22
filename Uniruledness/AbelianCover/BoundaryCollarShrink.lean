import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Sets.Opens

/-! Compact boundary collars can be narrowed to avoid any closed set
disjoint from their zero section. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace

noncomputable section

private abbrev CollarTime := Set.Ico (0 : ℝ) 1
private def collarZero : CollarTime := ⟨0, le_rfl, zero_lt_one⟩

/-- An open condition along the zero slice of a product with compact
first factor holds in a uniform neighborhood of that slice. -/
theorem exists_product_open_slice_subset {B T : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace T]
    (t₀ : T) {S : Set (B × T)} (hS : IsOpen S) (h₀ : ∀ b, (b, t₀) ∈ S) :
    ∃ V : Opens T, t₀ ∈ V ∧ (Set.univ : Set B) ×ˢ (V : Set T) ⊆ S := by
  have h₀' : (Set.univ : Set B) ×ˢ {t₀} ⊆ S := by
    rintro ⟨b, t⟩ ⟨_, ht⟩
    have ht' : t = t₀ := mem_singleton_iff.mp ht
    rw [ht']
    exact h₀ b
  obtain ⟨U, V, _, hVo, hU, hV, hSub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hS h₀'
  exact ⟨⟨V, hVo⟩, hV (mem_singleton _), (prod_mono_left hU).trans hSub⟩

private def collarTimeStrip (δ : ℝ) : Opens CollarTime :=
  ⟨{s | s.val < δ}, isOpen_lt continuous_subtype_val continuous_const⟩

private def collarTimeRescale {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    CollarTime ≃ₜ collarTimeStrip δ where
  toFun s := ⟨⟨δ * s.val, mul_nonneg hδ.le s.property.1,
      (mul_lt_of_lt_one_right hδ s.property.2).trans_le hδ₁⟩, mul_lt_of_lt_one_right hδ s.property.2⟩
  invFun s := ⟨s.val.val / δ, div_nonneg s.val.property.1 hδ.le, (div_lt_one hδ).mpr s.property⟩
  left_inv s := Subtype.ext (mul_div_cancel_left₀ _ hδ.ne')
  right_inv s := Subtype.ext (Subtype.ext (by
    change δ * (s.val.val / δ) = s.val.val
    field_simp))
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp continuous_subtype_val).div_const δ)).subtype_mk _

/-- Restrict a compact topological collar to an open neighborhood of
its zero section. The new collar has the same zero section and is
obtained by a positive rescaling of time. -/
theorem exists_shrunken_compact_boundary_collar {B M : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace M]
    (U O : Opens M) (e : (B × CollarTime) ≃ₜ U)
    (h₀ : ∀ b, (e (b, collarZero)).val ∈ O) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1),
      ∃ (V : Opens M), V ≤ O ∧
        ∃ e' : (B × CollarTime) ≃ₜ V, ∀ b t,
          (e' (b, t)).val = (e (b, (collarTimeRescale hδ hδ₁ t).val)).val := by
  let S : Set (B × CollarTime) := (Subtype.val ∘ e) ⁻¹' (O : Set M)
  have hS : IsOpen S := O.isOpen.preimage (continuous_subtype_val.comp e.continuous)
  obtain ⟨V₀, hV₀, hV₀S⟩ := exists_product_open_slice_subset collarZero hS h₀
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp V₀.isOpen collarZero hV₀
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hStrip (s : CollarTime) (hs : s.val < δ) : s ∈ V₀ := by
    apply hεV
    change dist s.val (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg s.property.1]
    exact hs.trans_le (min_le_left _ _)
  let E := collarTimeRescale hδ hδ₁
  let F : B × CollarTime → M := fun x => (e (x.1, (E x.2).val)).val
  have hF : IsOpenEmbedding F := U.isOpenEmbedding'.comp
    (e.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap (collarTimeStrip δ).isOpenEmbedding').comp
      ((Homeomorph.refl B).prodCongr E).isOpenEmbedding))
  let V : Opens M := ⟨range F, hF.isOpen_range⟩
  have hVO : V ≤ O := by
    rintro _ ⟨⟨b, t⟩, rfl⟩
    exact hV₀S ⟨mem_univ _, hStrip _ (E t).property⟩
  exact ⟨δ, hδ, hδ₁, V, hVO, hF.isEmbedding.toHomeomorph, fun _ _ => rfl⟩

/-- An open embedding of a retained neighborhood extends the old
compact boundary collar to a collar of the new boundary, provided
the embedding preserves interior points and covers the new boundary. -/
theorem exists_transferred_compact_boundary_collar {B M N : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace M] [TopologicalSpace N]
    (U O : Opens M) (e : (B × CollarTime) ≃ₜ U)
    (h₀ : ∀ b, (e (b, collarZero)).val ∈ O)
    (R : Set M) (S : Set N) (hBoundary : Rᶜ ⊆ U)
    (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ R)
    (j : O → N) (hj : IsOpenEmbedding j)
    (hInterior : ∀ p : O, p.val ∈ R → j p ∈ S)
    (hNewBoundary : ∀ q ∈ Sᶜ, ∃ p : O, p.val ∈ Rᶜ ∧ j p = q) :
    ∃ V : Opens N, ∃ e' : (B × CollarTime) ≃ₜ V,
      Sᶜ ⊆ V ∧ (∀ b t, 0 < t.val → (e' (b, t)).val ∈ S) ∧
      ∀ b, (e' (b, collarZero)).val = j ⟨(e (b, collarZero)).val, h₀ b⟩ := by
  obtain ⟨δ, hδ, hδ₁, W, hWO, E, hE⟩ := exists_shrunken_compact_boundary_collar U O e h₀
  let F (x : B × CollarTime) : N := j ⟨(E x).val, hWO (E x).property⟩
  have hF : IsOpenEmbedding F := hj.comp ((Opens.isOpenEmbedding_of_le hWO).comp E.isOpenEmbedding)
  let V : Opens N := ⟨range F, hF.isOpen_range⟩
  let e' : (B × CollarTime) ≃ₜ V := hF.isEmbedding.toHomeomorph
  have hZero (b : B) : F (b, collarZero) = j ⟨(e (b, collarZero)).val, h₀ b⟩ := by
    apply congrArg j
    apply Subtype.ext
    change (E (b, collarZero)).val = (e (b, collarZero)).val
    rw [hE]
    have he : (collarTimeRescale hδ hδ₁ collarZero).val = collarZero := by
      apply Subtype.ext
      change δ * 0 = 0
      rw [mul_zero]
    rw [he]
  refine ⟨V, e', ?_, ?_, hZero⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hNewBoundary q hq
    let p' : U := ⟨p.val, hBoundary hp⟩
    let b := (e.symm p').1
    let t := (e.symm p').2
    have he : (e (b, t)).val = p.val := congrArg Subtype.val (e.apply_symm_apply p')
    have hNot : ¬ 0 < t.val := fun ht => hp (he ▸ hPositive b t ht)
    have ht : t = collarZero := Subtype.ext (le_antisymm (le_of_not_gt hNot) t.property.1)
    refine ⟨(b, collarZero), (hZero b).trans (congrArg j (Subtype.ext ?_))⟩
    change (e (b, collarZero)).val = p.val
    rw [← ht]
    exact he
  · intro b t ht
    change F (b, t) ∈ S
    apply hInterior
    change (E (b, t)).val ∈ R
    rw [hE]
    exact hPositive b _ (mul_pos hδ ht)

end

end Uniruledness.AbelianCover
