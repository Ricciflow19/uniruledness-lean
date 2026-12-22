import Uniruledness.AbelianCover.SplitCoverGlueSections

/-!
# Gluing morphisms over a separated target using a common dominant point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Morphisms on an open cover of a reduced scheme glue over a separated
target if they all restrict to the same morphism at a common dominant point. -/
theorem glueOver_of_dominant {X Y S W : Scheme.{u}} [IsReduced X]
    (x : X ⟶ S) (y : Y ⟶ S) [IsSeparated y]
    (C : X.OpenCover) (d : W ⟶ X) [IsDominant d] (a : W ⟶ Y) (hBase : d ≫ x = a ≫ y)
    (di : ∀ i : C.I₀, W ⟶ C.X i) (hdi : ∀ i, di i ≫ C.f i = d)
    (f : ∀ i : C.I₀, C.X i ⟶ Y) (hf : ∀ i, f i ≫ y = C.f i ≫ x)
    (ha : ∀ i, di i ≫ f i = a) :
    ∃! g : X ⟶ Y, g ≫ y = x ∧ ∀ i, C.f i ≫ g = f i := by
  let p := pullback.fst x y
  let q := pullback.snd x y
  let b := pullback.lift d a hBase
  let s (i : C.I₀) := pullback.lift (C.f i) (f i) (hf i).symm
  have hs (i : C.I₀) : s i ≫ p = C.f i := pullback.lift_fst _ _ _
  have hq (i : C.I₀) : s i ≫ q = f i := pullback.lift_snd _ _ _
  have hA (i : C.I₀) : di i ≫ s i = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, hs, hdi]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hq, ha]
      exact (pullback.lift_snd _ _ _).symm
  obtain ⟨t, ⟨ht, hT⟩, _⟩ := glueSections_of_dominant p C d di hdi s hs b hA
  let g := t ≫ q
  have hg (i : C.I₀) : C.f i ≫ g = f i := by
    rw [show C.f i ≫ g = (C.f i ≫ t) ≫ q from (Category.assoc _ _ _).symm, hT, hq]
  refine ⟨g, ⟨?_, hg⟩, ?_⟩
  · change (t ≫ q) ≫ y = x
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht, Category.id_comp]
  · intro g' hg'
    exact C.hom_ext g' g fun i => (hg'.2 i).trans (hg i).symm

end

end Uniruledness.AbelianCover
