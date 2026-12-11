import Uniruledness.AbelianCover.SegreProjectiveEmbedding

/-!
# Products of closed subschemes of projective space
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Closed embeddings of the two factors give a closed embedding of
their product, with coordinates given by the Segre products. -/
theorem exists_projectiveProductEmbedding {X Y : Scheme.{u}} {I J : Type u}
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (x : X ⟶ Spec (CommRingCat.of K)) (y : Y ⟶ Spec (CommRingCat.of K))
    (i : X ⟶ polynomialProjectiveSpace I K) (j : Y ⟶ polynomialProjectiveSpace J K)
    (hi : IsClosedImmersion i) (hj : IsClosedImmersion j)
    (hx : i ≫ polynomialProjectiveStructureMap I K = x)
    (hy : j ≫ polynomialProjectiveStructureMap J K = y) :
    ∃ f : pullback x y ⟶ polynomialProjectiveSpace (I × J) K,
      IsClosedImmersion f ∧
        f ≫ polynomialProjectiveStructureMap (I × J) K = pullback.fst x y ≫ x := by
  classical
  let a := polynomialProjectiveStructureMap I K
  let b := polynomialProjectiveStructureMap J K
  let m := pullback.map x y a b i j (𝟙 _) ((Category.comp_id _).trans hx.symm)
    ((Category.comp_id _).trans hy.symm)
  letI : IsClosedImmersion m := (MorphismProperty.pullbackMap (P := @IsClosedImmersion)
    hi hj hx.symm hy.symm)
  obtain ⟨s, hS, hs⟩ := exists_segreProjectiveClosedImmersion (I := I) (J := J) K
  letI : IsClosedImmersion s := hS
  refine ⟨m ≫ s, inferInstance, ?_⟩
  have hm : m ≫ pullback.fst a b = pullback.fst x y ≫ i := by
    simp only [m, pullback.lift_fst]
  rw [Category.assoc, hs, ← Category.assoc m, hm, Category.assoc, hx]

end Uniruledness.AbelianCover
