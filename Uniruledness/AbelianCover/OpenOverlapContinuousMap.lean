import Uniruledness.AbelianCover.OpenOverlapGluing

/-! Continuous maps defined on two open pieces descend to their
gluing when they agree on the overlap. -/

namespace Uniruledness.AbelianCover

open Function Set Topology

noncomputable section

universe u

variable {M N : Type u} {Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]

/-- A pair of continuous maps agreeing through the overlap determines
a continuous map on the glued space. -/
theorem openOverlapGlue_exists_continuousMap (e : OpenPartialHomeomorph M N)
    (f : C(M, Z)) (g : C(N, Z)) (h : ∀ x ∈ e.source, f x = g (e x)) :
    ∃ F : C(OpenOverlapGlue e, Z),
      (∀ x, F (openOverlapGlueInl e x) = f x) ∧ (∀ y, F (openOverlapGlueInr e y) = g y) := by
  let i := openOverlapGlueInl e
  let j := openOverlapGlueInr e
  let q : M ⊕ N → OpenOverlapGlue e := Sum.elim i j
  let v : M ⊕ N → Z := Sum.elim f g
  have hSurj : Surjective q := by
    intro z
    rcases openOverlapGlue_cover e z with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩
  have hFactor : FactorsThrough v q := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg f ((openOverlapGlueInl_isOpenEmbedding e).injective hab)
      | inr y =>
        obtain ⟨hx, hxy⟩ := (openOverlapGlueInl_eq_inr_iff e x y).mp hab
        exact (h x hx).trans (congrArg g hxy)
    | inr x =>
      cases b with
      | inl y =>
        obtain ⟨hy, hyx⟩ := (openOverlapGlueInl_eq_inr_iff e y x).mp hab.symm
        exact (congrArg g hyx.symm).trans (h y hy).symm
      | inr y => exact congrArg g ((openOverlapGlueInr_isOpenEmbedding e).injective hab)
  let F (z : OpenOverlapGlue e) := v ((hSurj z).choose)
  have hF (z : M ⊕ N) : F (q z) = v z := hFactor (hSurj (q z)).choose_spec
  have hf : F ∘ i = f := funext fun x => hF (Sum.inl x)
  have hg : F ∘ j = g := funext fun y => hF (Sum.inr y)
  have hCont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (openOverlapGlueInl_isOpenEmbedding e).continuousAt_iff.mp (hf.symm ▸ f.continuous.continuousAt)
    · exact (openOverlapGlueInr_isOpenEmbedding e).continuousAt_iff.mp (hg.symm ▸ g.continuous.continuousAt)
  exact ⟨⟨F, hCont⟩, congrFun hf, congrFun hg⟩

end

end Uniruledness.AbelianCover
