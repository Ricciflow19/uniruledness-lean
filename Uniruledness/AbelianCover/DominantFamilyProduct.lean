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
  letI : IsSchemeTheoreticallyDominant q := IsSchemeTheoreticallyDominant.of_isDominant q
  refine ⟨j, k, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact pullbackRightPullbackFstIso_inv_snd_fst z t q
  · simp only [k, e', c, Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst,
      pullback.congrHom_hom_fst_assoc]
  · simp only [j, e, k, e', c, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd,
      pullback.congrHom_hom_snd]

end

end Uniruledness.AbelianCover
