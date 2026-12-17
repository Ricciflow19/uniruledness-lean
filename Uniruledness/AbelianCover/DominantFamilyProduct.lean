import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Dominant families after products over the ground scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable {U Z P T S : Scheme.{u}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A dominant map from an open parameter family stays dominant after
product with a flat scheme over the ground scheme. The new domain stays
open in the corresponding product of the parameter space. -/
theorem dominantOpenFamily_product (q : U ⟶ Z) (i : U ⟶ P)
    (z : Z ⟶ S) (a : P ⟶ S) (t : T ⟶ S) (h : q ≫ z = i ≫ a)
    [IsReduced Z] [IsDominant q] [QuasiCompact q] [IsOpenImmersion i] [Flat t] :
    ∃ (j : pullback (q ≫ z) t ⟶ pullback z t) (k : pullback (q ≫ z) t ⟶ pullback a t),
      IsDominant j ∧ IsOpenImmersion k ∧
      j ≫ pullback.fst z t = pullback.fst (q ≫ z) t ≫ q ∧
      k ≫ pullback.fst a t = pullback.fst (q ≫ z) t ≫ i ∧
      j ≫ pullback.snd z t = k ≫ pullback.snd a t := by
  let e := pullbackRightPullbackFstIso z t q
  let c := pullback.congrHom h (rfl : t = t)
  let e' := pullbackRightPullbackFstIso a t i
  let j := e.inv ≫ pullback.snd q (pullback.fst z t)
  let k := c.hom ≫ e'.inv ≫ pullback.snd i (pullback.fst a t)
  have hC {f g : U ⟶ S} (e : f = g) :
      (pullback.congrHom e (rfl : t = t)).hom ≫ pullback.fst g t = pullback.fst f t ∧
      (pullback.congrHom e (rfl : t = t)).hom ≫ pullback.snd g t = pullback.snd f t := by
    subst g
    simp [pullback.congrHom]
  letI : IsSchemeTheoreticallyDominant q := IsSchemeTheoreticallyDominant.of_isDominant q
  refine ⟨j, k, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact pullbackRightPullbackFstIso_inv_snd_fst z t q
  · simp only [k, e', Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst]
    rw [← Category.assoc c.hom, (hC h).1]
  · simp only [j, e, k, e', c, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd, (hC h).2]

end

end Uniruledness.AbelianCover
