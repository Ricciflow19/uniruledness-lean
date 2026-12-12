import Uniruledness.AbelianCover.ComplexSegreSchemePoints
import Uniruledness.AbelianCover.NormalizationCompactComplexPoints

/-!
# Complex points of a closed subscheme of a projective product
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

private abbrev P (I : Type) := ℙ ℂ (I → ℂ)
private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev b (I : Type) := polynomialProjectiveStructureMap I ℂ

/-- Pairs of projective complex points which lift to a subscheme of the product. -/
def projectiveProductComplexPointImage {Z : Scheme} (j : Z ⟶ SegreSource ℂ I J) :
    Set (P I × P J) :=
  {q | ∃ x : C ⟶ Z, x ≫ j = complexProjectiveProductPoint q}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion into a projective product gives a closed set in
the ordinary product topology of the two complex projective spaces. -/
theorem projectiveProductComplexPointImage_isClosed [Nonempty I] [Nonempty J]
    {Z : Scheme} (j : Z ⟶ SegreSource ℂ I J) [IsClosedImmersion j] :
    IsClosed (projectiveProductComplexPointImage j) := by
  obtain ⟨f, _, hf⟩ := segreProjective_exists ℂ
    (Classical.choice ‹Nonempty I›) (Classical.choice ‹Nonempty J›)
  letI : IsClosedImmersion f := segreProjective_isClosedImmersion ℂ f hf
  have hEq : projectiveProductComplexPointImage j =
      complexSegreMap ⁻¹' projectiveComplexPointImage (I × J) (j ≫ f) := by
    ext q
    change (∃ x : C ⟶ Z, x ≫ j = complexProjectiveProductPoint q) ↔
      (∃ x : C ⟶ Z, x ≫ (j ≫ f) = complexProjectiveSchemePoint (I × J) (complexSegreMap q))
    rw [← segreProjective_comp_complexProjectiveProductPoint f hf]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [← Category.assoc, hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (cancel_mono f).mp (by rw [Category.assoc]; exact hx)⟩
  rw [hEq]
  exact (projectiveComplexPointImage_isClosed (I × J) (j ≫ f)).preimage complexSegreMap_continuous

theorem projectiveProductComplexPointImage_isCompact [Nonempty I] [Nonempty J]
    {Z : Scheme} (j : Z ⟶ SegreSource ℂ I J) [IsClosedImmersion j] :
    IsCompact (projectiveProductComplexPointImage j) := by
  letI : CompactSpace (P I) := complexProjectivization_compactSpace I
  letI : CompactSpace (P J) := complexProjectivization_compactSpace J
  exact (projectiveProductComplexPointImage_isClosed j).isCompact

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product model has exactly the scheme points over the given ground map. -/
def projectiveProductComplexPointImageEquiv {Z : Scheme} (z : Z ⟶ C)
    (j : Z ⟶ SegreSource ℂ I J) [IsClosedImmersion j]
    (h : j ≫ pullback.fst (b I) (b J) ≫ b I = z) :
    complexSchemePoints z ≃ projectiveProductComplexPointImage j := by
  let f := pullback.fst (b I) (b J)
  let g := pullback.snd (b I) (b J)
  let EL := complexProjectiveSchemePointsEquiv I
  let ER := complexProjectiveSchemePointsEquiv J
  have hR : j ≫ g ≫ b J = z := by
    change j ≫ pullback.snd (b I) (b J) ≫ b J = z
    rw [← pullback.condition (f := b I) (g := b J)]
    exact h
  let L (x : complexSchemePoints z) : complexSchemePoints (b I) :=
    ⟨x.val ≫ j ≫ f, by rw [Category.assoc, Category.assoc, h, x.property]⟩
  let R (x : complexSchemePoints z) : complexSchemePoints (b J) :=
    ⟨x.val ≫ j ≫ g, by rw [Category.assoc, Category.assoc, hR, x.property]⟩
  let q (x : complexSchemePoints z) := (EL.symm (L x), ER.symm (R x))
  have hq (x : complexSchemePoints z) : x.val ≫ j = complexProjectiveProductPoint (q x) := by
    apply pullback.hom_ext
    · rw [complexProjectiveProductPoint, pullback.lift_fst, Category.assoc]
      exact (congrArg Subtype.val (EL.apply_symm_apply (L x))).symm
    · rw [complexProjectiveProductPoint, pullback.lift_snd, Category.assoc]
      exact (congrArg Subtype.val (ER.apply_symm_apply (R x))).symm
  refine Equiv.ofBijective (fun x => ⟨q x, x.val, hq x⟩) ⟨?_, ?_⟩
  · intro x y hxy
    have he : q x = q y := congrArg Subtype.val hxy
    apply Subtype.ext
    exact (cancel_mono j).mp ((hq x).trans ((congrArg complexProjectiveProductPoint he).trans (hq y).symm))
  · intro t
    obtain ⟨x, hx⟩ := t.property
    have hGround : x ≫ z = 𝟙 C := by
      rw [← h, ← Category.assoc x j, hx, ← Category.assoc, complexProjectiveProductPoint,
        pullback.lift_fst]
      exact complexProjectiveSchemePoint_over_ground I t.val.1
    let y : complexSchemePoints z := ⟨x, hGround⟩
    refine ⟨y, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply EL.injective
      rw [EL.apply_symm_apply]
      apply Subtype.ext
      change x ≫ j ≫ f = complexProjectiveSchemePoint I t.val.1
      rw [← Category.assoc, hx, complexProjectiveProductPoint, pullback.lift_fst]
    · apply ER.injective
      rw [ER.apply_symm_apply]
      apply Subtype.ext
      change x ≫ j ≫ g = complexProjectiveSchemePoint J t.val.2
      rw [← Category.assoc, hx, complexProjectiveProductPoint, pullback.lift_snd]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a point obtained from the closed product model recovers
its projective pair as a scheme morphism. -/
theorem projectiveProductComplexPointImageEquiv_symm_comp {Z : Scheme} (z : Z ⟶ C)
    (j : Z ⟶ SegreSource ℂ I J) [IsClosedImmersion j]
    (h : j ≫ pullback.fst (b I) (b J) ≫ b I = z) (q : projectiveProductComplexPointImage j) :
    ((projectiveProductComplexPointImageEquiv z j h).symm q).val ≫ j =
      complexProjectiveProductPoint q.val := by
  let e := projectiveProductComplexPointImageEquiv z j h
  let x := e.symm q
  suffices x.val ≫ j = complexProjectiveProductPoint (e x).val by
    simpa only [x, e.apply_symm_apply q] using this
  apply pullback.hom_ext
  · rw [complexProjectiveProductPoint, pullback.lift_fst, Category.assoc]
    let EL := complexProjectiveSchemePointsEquiv I
    let L : complexSchemePoints (b I) :=
      ⟨x.val ≫ j ≫ pullback.fst (b I) (b J), by rw [Category.assoc, Category.assoc, h, x.property]⟩
    change L.val = (EL (EL.symm L)).val
    exact congrArg Subtype.val (EL.apply_symm_apply L).symm
  · rw [complexProjectiveProductPoint, pullback.lift_snd, Category.assoc]
    let ER := complexProjectiveSchemePointsEquiv J
    let R : complexSchemePoints (b J) := ⟨x.val ≫ j ≫ pullback.snd (b I) (b J), by
      rw [Category.assoc, Category.assoc, ← pullback.condition, h, x.property]⟩
    change R.val = (ER (ER.symm R)).val
    exact congrArg Subtype.val (ER.apply_symm_apply R).symm

end

end Uniruledness.AbelianCover
