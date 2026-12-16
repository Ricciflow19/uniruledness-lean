import Uniruledness.AbelianCover.OpenOverlapContinuousMap

/-! Open embeddings restrict to height fibers, and a matching
two-piece open cover identifies the glued space. -/

namespace Uniruledness.AbelianCover

open Function Set Topology

noncomputable section

universe u

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- Restrict an open embedding to one fiber of a height that it
preserves. Its image is the portion of the target fiber in the
original open image. -/
theorem openEmbedding_heightFiber {i : M → P} (hi : IsOpenEmbedding i)
    (f : M → ℝ) (F : P → ℝ) (hF : ∀ x, F (i x) = f x) (a : ℝ) :
    IsOpenEmbedding (fun x : {x // f x = a} =>
      (⟨i x.val, (hF x.val).trans x.property⟩ : {z // F z = a})) := by
  let j (x : {x // f x = a}) : {z // F z = a} := ⟨i x.val, (hF x.val).trans x.property⟩
  have hEmb : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (hi.isEmbedding.comp IsEmbedding.subtypeVal)
  have hRange : range j = (Subtype.val : {z // F z = a} → P) ⁻¹' range i := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_range_self x.val
    · rintro ⟨x, hx⟩
      have h : f x = a := (hF x).symm.trans ((congrArg F hx).trans y.property)
      exact ⟨⟨x, h⟩, Subtype.ext hx⟩
  exact ⟨hEmb, hRange.symm ▸ hi.isOpen_range.preimage continuous_subtype_val⟩

set_option maxHeartbeats 5400000 in
/-- A two-piece open cover with the prescribed overlap is
homeomorphic to the open gluing, by the given piece maps. -/
theorem exists_openOverlapGlue_homeomorph_of_open_cover
    (e : OpenPartialHomeomorph M N)
    (f : M → P) (g : N → P) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hGraph : ∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y)
    (hCover : ∀ z : P, z ∈ range f ∪ range g) :
    ∃ D : OpenOverlapGlue e ≃ₜ P,
      (∀ x, D (openOverlapGlueInl e x) = f x) ∧ ∀ y, D (openOverlapGlueInr e y) = g y := by
  let i := openOverlapGlueInl e
  let j := openOverlapGlueInr e
  obtain ⟨F, hF, hG⟩ := openOverlapGlue_exists_continuousMap e ⟨f, hf.continuous⟩ ⟨g, hg.continuous⟩
    (fun x hx => (hGraph x (e x)).mpr ⟨hx, rfl⟩)
  have hInj : Injective F := by
    intro z w h
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases openOverlapGlue_cover e w with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact congrArg i (hf.injective ((hF x).symm.trans (h.trans (hF x'))))
    · exact (openOverlapGlueInl_eq_inr_iff e x y').mpr
        ((hGraph x y').mp ((hF x).symm.trans (h.trans (hG y'))))
    · exact ((openOverlapGlueInl_eq_inr_iff e x' y).mpr
        ((hGraph x' y).mp ((hF x').symm.trans (h.symm.trans (hG y))))).symm
    · exact congrArg j (hg.injective ((hG y).symm.trans (h.trans (hG y'))))
  have hSurj : Surjective F := by
    intro z
    rcases hCover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨i x, hF x⟩
    · exact ⟨j y, hG y⟩
  have hOpen : IsOpenMap F := by
    intro S hS
    have hIm : F '' S = f '' (i ⁻¹' S) ∪ g '' (j ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases openOverlapGlue_cover e w with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact Or.inl ⟨x, hw, (hF x).symm⟩
        · exact Or.inr ⟨y, hw, (hG y).symm⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨i x, hx, hF x⟩
        · exact ⟨j y, hy, hG y⟩
    rw [hIm]
    exact (hf.isOpenMap _ (hS.preimage (openOverlapGlueInl_isOpenEmbedding e).continuous)).union
      (hg.isOpenMap _ (hS.preimage (openOverlapGlueInr_isOpenEmbedding e).continuous))
  have hEmb := IsOpenEmbedding.of_continuous_injective_isOpenMap F.continuous hInj hOpen
  exact ⟨hEmb.isEmbedding.toHomeomorphOfSurjective hSurj, hF, hG⟩

set_option maxHeartbeats 6200000 in
/-- The overlap graph determines the homeomorphism between two
spaces carrying the same two-piece open cover. -/
theorem exists_homeomorph_of_matching_open_covers
    {Q : Type u} [TopologicalSpace Q] [Nonempty M] [Nonempty N]
    (f : M → P) (g : N → P) (f' : M → Q) (g' : N → Q)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hf' : IsOpenEmbedding f') (hg' : IsOpenEmbedding g')
    (hCover : ∀ z : P, z ∈ range f ∪ range g) (hCover' : ∀ z : Q, z ∈ range f' ∪ range g')
    (hRel : ∀ x y, f x = g y ↔ f' x = g' y) :
    ∃ D : P ≃ₜ Q, (∀ x, D (f x) = f' x) ∧ ∀ y, D (g y) = g' y := by
  let A := hf.toOpenPartialHomeomorph f
  let B := hg.toOpenPartialHomeomorph g
  let e := A.trans B.symm
  have hA : A.source = univ := hf.toOpenPartialHomeomorph_source f
  have hB : B.source = univ := hg.toOpenPartialHomeomorph_source g
  have hBT : B.target = range g := hg.toOpenPartialHomeomorph_target g
  have hAf : (A : M → P) = f := hf.toOpenPartialHomeomorph_apply f
  have hBg : (B : N → P) = g := hg.toOpenPartialHomeomorph_apply g
  have hEq (x : M) (y : N) : f x = g y ↔ x ∈ e.source ∧ e x = y := by
    constructor
    · intro h
      have hx : A x = B y := by rw [hAf, hBg]; exact h
      have hxA : x ∈ A.source := hA.symm ▸ mem_univ x
      refine ⟨⟨hxA, ?_⟩, ?_⟩
      · change A x ∈ B.target
        rw [hBT, hAf]
        exact ⟨y, h.symm⟩
      · change B.symm (A x) = y
        rw [hx]
        exact B.left_inv (hB.symm ▸ mem_univ y)
    · rintro ⟨hx, rfl⟩
      have hBT' : A x ∈ B.target := hx.2
      rw [← hAf, ← hBg]
      exact (B.right_inv hBT').symm
  obtain ⟨D, hLeft, hRight⟩ := exists_openOverlapGlue_homeomorph_of_open_cover e f g hf hg hEq hCover
  obtain ⟨D', hLeft', hRight'⟩ := exists_openOverlapGlue_homeomorph_of_open_cover e f' g' hf' hg'
    (fun x y => (hRel x y).symm.trans (hEq x y)) hCover'
  refine ⟨D.symm.trans D', ?_, ?_⟩
  · intro x
    change D' (D.symm (f x)) = f' x
    rw [← hLeft x, D.symm_apply_apply, hLeft']
  · intro y
    change D' (D.symm (g y)) = g' y
    rw [← hRight y, D.symm_apply_apply, hRight']

end

end Uniruledness.AbelianCover
