import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Gluing local sections of a separated morphism at the generic point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option backward.isDefEq.respectTransparency false in
/-- If local sections of a separated morphism agree over a common dominant
point, they glue uniquely on a reduced base. -/
theorem glueSections_of_dominant {X Y W : Scheme.{u}} [IsReduced X]
    (p : Y ⟶ X) [IsSeparated p] (C : X.OpenCover) (d : W ⟶ X) [IsDominant d]
    (di : ∀ i : C.I₀, W ⟶ C.X i) (hdi : ∀ i, di i ≫ C.f i = d)
    (s : ∀ i : C.I₀, C.X i ⟶ Y) (hs : ∀ i, s i ≫ p = C.f i)
    (a : W ⟶ Y) (ha : ∀ i, di i ≫ s i = a) :
    ∃! t : X ⟶ Y, t ≫ p = 𝟙 X ∧ ∀ i, C.f i ≫ t = s i := by
  have hGlue (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ s i = pullback.snd (C.f i) (C.f j) ≫ s j := by
    let u := pullback.fst (C.f i) (C.f j)
    let v := pullback.snd (C.f i) (C.f j)
    let b := pullback.lift (di i) (di j) ((hdi i).trans (hdi j).symm)
    let _ : IsOpenImmersion (C.f i) := inferInstance
    let _ : IsOpenImmersion (C.f j) := inferInstance
    let _ : IsOpenImmersion u := inferInstance
    let _ : IsReduced (pullback (C.f i) (C.f j)) := isReduced_of_isOpenImmersion (u ≫ C.f i)
    have hb : b ≫ (u ≫ C.f i) = d := by
      rw [← Category.assoc, pullback.lift_fst, hdi]
    let _ : IsDominant (b ≫ (u ≫ C.f i)) := hb.symm ▸ inferInstanceAs (IsDominant d)
    let _ : IsDominant b := IsDominant.of_comp_of_isOpenImmersion b (u ≫ C.f i)
    refine ext_of_isDominant_of_isSeparated p ?_ b ?_
    · simp only [Category.assoc, hs, u, v]
      exact pullback.condition
    · simp only [← Category.assoc, u, v, pullback.lift_fst, pullback.lift_snd, ha]
  let t := C.glueMorphisms s hGlue
  have ht (i : C.I₀) : C.f i ≫ t = s i := C.ι_glueMorphisms s hGlue i
  refine ⟨t, ⟨?_, ht⟩, ?_⟩
  · apply C.hom_ext
    intro i
    rw [← Category.assoc, ht, hs, Category.comp_id]
  · intro t' ht'
    apply C.hom_ext
    intro i
    exact (ht'.2 i).trans (ht i).symm

end Uniruledness.AbelianCover
