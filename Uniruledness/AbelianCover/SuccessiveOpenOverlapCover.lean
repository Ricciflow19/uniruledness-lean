import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! Two successive gluings with disjoint attaching regions have a
cover by one common exterior and the two attached pieces. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E M N P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace P] [ChartedSpace E P]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ P]

private abbrev J := 𝓘(ℝ, E)

set_option maxHeartbeats 6800000 in
/-- If the second gluing retains the first cap and its overlap
misses that cap, the two caps and the common exterior cover the
final manifold with the expected pairwise overlap relations. -/
theorem exists_three_piece_cover_of_successive_openOverlap_gluings
    (e₁ : OpenPartialHomeomorph M N)
    (he₁ : ContMDiffOn (J (E := E)) (J (E := E)) ∞ e₁ e₁.source)
    (hei₁ : ContMDiffOn (J (E := E)) (J (E := E)) ∞ e₁.symm e₁.target)
    (U : Opens (OpenOverlapGlue e₁)) (e₂ : OpenPartialHomeomorph U P)
    (hN : ∀ y : N, openOverlapGlueInr e₁ y ∈ U)
    (hNOut : ∀ y : N, (⟨openOverlapGlueInr e₁ y, hN y⟩ : U) ∉ e₂.source) :
    letI := openOverlapChartedSpace (E := E) e₁
    letI := openOverlapGlue_isManifold e₁ he₁ hei₁
    ∀ (he₂ : ContMDiffOn (J (E := E)) (J (E := E)) ∞ e₂ e₂.source)
      (hei₂ : ContMDiffOn (J (E := E)) (J (E := E)) ∞ e₂.symm e₂.target),
      letI := openOverlapChartedSpace (E := E) e₂
      letI := openOverlapGlue_isManifold e₂ he₂ hei₂
      let W : Opens M := ⟨openOverlapGlueInl e₁ ⁻¹' U, U.isOpen.preimage
        (openOverlapGlueInl_isOpenEmbedding e₁).continuous⟩
      let i (x : W) : U := ⟨openOverlapGlueInl e₁ x.val, x.property⟩
      let j (y : N) : U := ⟨openOverlapGlueInr e₁ y, hN y⟩
      let f : W → OpenOverlapGlue e₂ := openOverlapGlueInl e₂ ∘ i
      let g : N → OpenOverlapGlue e₂ := openOverlapGlueInl e₂ ∘ j
      let h : P → OpenOverlapGlue e₂ := openOverlapGlueInr e₂
      Injective f ∧ Injective g ∧ Injective h ∧
      IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ f ∧
      IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ g ∧
      IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ h ∧
      (∀ x y, f x = g y ↔ x.val ∈ e₁.source ∧ e₁ x.val = y) ∧
      (∀ x z, f x = h z ↔ i x ∈ e₂.source ∧ e₂ (i x) = z) ∧
      Disjoint (range g) (range h) ∧
      ∀ z : OpenOverlapGlue e₂, z ∈ range f ∪ (range g ∪ range h) := by
  let := openOverlapChartedSpace (E := E) e₁
  let := openOverlapGlue_isManifold e₁ he₁ hei₁
  intro he₂ hei₂
  let := openOverlapChartedSpace (E := E) e₂
  let := openOverlapGlue_isManifold e₂ he₂ hei₂
  intro W i j f g h
  let L₁ := openOverlapGlueInl e₁
  let R₁ := openOverlapGlueInr e₁
  let L₂ := openOverlapGlueInl e₂
  let R₂ := openOverlapGlueInr e₂
  have hL₁ := (openOverlapGlueInl_isOpenEmbedding e₁).injective
  have hR₁ := (openOverlapGlueInr_isOpenEmbedding e₁).injective
  have hL₂ := (openOverlapGlueInl_isOpenEmbedding e₂).injective
  have hR₂ := (openOverlapGlueInr_isOpenEmbedding e₂).injective
  obtain ⟨hLD₁, hRD₁⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e₁ he₁ hei₁
  obtain ⟨hLD₂, hRD₂⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e₂ he₂ hei₂
  have hI : Injective i := fun _ _ hEq => Subtype.ext (hL₁ (congrArg Subtype.val hEq))
  have hJ : Injective j := fun _ _ hEq => hR₁ (congrArg Subtype.val hEq)
  have hID : IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ i :=
    isLocalDiffeomorph_to_opens
      (fun x => (isLocalDiffeomorph_opensInclusion (I := J (E := E)) W x).comp _ _ (hLD₁ x.val))
      U (fun x => x.property)
  have hJD : IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ j :=
    isLocalDiffeomorph_to_opens hRD₁ U hN
  have hFD : IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ f :=
    fun x => (hID x).comp _ _ (hLD₂ (i x))
  have hGD : IsLocalDiffeomorph (J (E := E)) (J (E := E)) ∞ g :=
    fun y => (hJD y).comp _ _ (hLD₂ (j y))
  refine ⟨hL₂.comp hI, hL₂.comp hJ, hR₂, hFD, hGD, hRD₂, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hRel : L₁ x.val = R₁ y ↔ x.val ∈ e₁.source ∧ e₁ x.val = y :=
      openOverlapGlueInl_eq_inr_iff e₁ x.val y
    exact ⟨fun hEq => hRel.mp (congrArg Subtype.val (hL₂ hEq)),
      fun hr => congrArg L₂ (Subtype.ext (hRel.mpr hr))⟩
  · intro x z
    exact openOverlapGlueInl_eq_inr_iff e₂ (i x) z
  · apply Set.disjoint_left.mpr
    rintro z ⟨y, rfl⟩ ⟨w, hw⟩
    have he : L₂ (j y) = R₂ w := hw.symm
    exact hNOut y ((openOverlapGlueInl_eq_inr_iff e₂ (j y) w).mp he).1
  · intro z
    rcases openOverlapGlue_cover e₂ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rcases openOverlapGlue_cover e₁ x.val with ⟨v, hv⟩ | ⟨v, hv⟩
      · have hvU : L₁ v ∈ U := by
          change openOverlapGlueInl e₁ v ∈ U
          rw [hv]
          exact x.property
        exact Or.inl ⟨⟨v, hvU⟩, congrArg L₂ (Subtype.ext hv)⟩
      · exact Or.inr (Or.inl ⟨v, congrArg L₂ (Subtype.ext hv)⟩)
    · exact Or.inr (Or.inr (mem_range_self y))

end

end Uniruledness.AbelianCover
