import Uniruledness.AbelianCover.ClosedProjectiveProductComplexPoints
import Uniruledness.AbelianCover.ProjectiveProductEmbedding

/-!
# Complex topology of products of closed projective schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev P (A : Type) := polynomialProjectiveSpace A ℂ
private abbrev p (A : Type) := polynomialProjectiveStructureMap A ℂ

variable {X Y : Scheme.{0}} (x : X ⟶ C) (y : Y ⟶ C)
  (i : X ⟶ P I) (j : Y ⟶ P J) (hi : i ≫ p I = x) (hj : j ≫ p J = y)

/-- The pullback morphism to the two projective factors. -/
def complexProjectivePullbackMap : pullback x y ⟶ SegreSource ℂ I J :=
  pullback.map x y (p I) (p J) i j (𝟙 C) ((Category.comp_id _).trans hi.symm)
    ((Category.comp_id _).trans hj.symm)

private theorem complexProjectivePullbackMap_fst :
    complexProjectivePullbackMap x y i j hi hj ≫ pullback.fst (p I) (p J) = pullback.fst x y ≫ i := by
  simp only [complexProjectivePullbackMap, pullback.lift_fst]

private theorem complexProjectivePullbackMap_snd :
    complexProjectivePullbackMap x y i j hi hj ≫ pullback.snd (p I) (p J) = pullback.snd x y ≫ j := by
  simp only [complexProjectivePullbackMap, pullback.lift_snd]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex points of the scheme pullback in the projective
product are exactly the pairs of points of the two factors. -/
theorem complexProjectivePullbackMap_pointImage :
    projectiveProductComplexPointImage (complexProjectivePullbackMap x y i j hi hj) =
      projectiveComplexPointImage I i ×ˢ projectiveComplexPointImage J j := by
  let f := pullback.fst (p I) (p J)
  let g := pullback.snd (p I) (p J)
  let M := complexProjectivePullbackMap x y i j hi hj
  have hM₁ : M ≫ f = pullback.fst x y ≫ i := complexProjectivePullbackMap_fst x y i j hi hj
  have hM₂ : M ≫ g = pullback.snd x y ≫ j := complexProjectivePullbackMap_snd x y i j hi hj
  ext q
  constructor
  · rintro ⟨a, ha⟩
    have h₁ := congrArg (fun u : C ⟶ SegreSource ℂ I J => u ≫ f) ha
    have h₂ := congrArg (fun u : C ⟶ SegreSource ℂ I J => u ≫ g) ha
    change (a ≫ M) ≫ f = complexProjectiveProductPoint q ≫ f at h₁
    change (a ≫ M) ≫ g = complexProjectiveProductPoint q ≫ g at h₂
    rw [Category.assoc, hM₁, ← Category.assoc, complexProjectiveProductPoint, pullback.lift_fst] at h₁
    rw [Category.assoc, hM₂, ← Category.assoc, complexProjectiveProductPoint, pullback.lift_snd] at h₂
    exact ⟨⟨a ≫ pullback.fst x y, h₁⟩, ⟨a ≫ pullback.snd x y, h₂⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hA : a ≫ x = 𝟙 C := by
      rw [← hi, ← Category.assoc, ha]
      exact complexProjectiveSchemePoint_over_ground I q.1
    have hB : b ≫ y = 𝟙 C := by
      rw [← hj, ← Category.assoc, hb]
      exact complexProjectiveSchemePoint_over_ground J q.2
    let c := pullback.lift a b (hA.trans hB.symm)
    refine ⟨c, ?_⟩
    change c ≫ M = complexProjectiveProductPoint q
    apply pullback.hom_ext
    · change (c ≫ M) ≫ f = complexProjectiveProductPoint q ≫ f
      rw [Category.assoc, hM₁, ← Category.assoc]
      change (c ≫ pullback.fst x y) ≫ i = _
      rw [show c ≫ pullback.fst x y = a from pullback.lift_fst _ _ _, ha,
        complexProjectiveProductPoint, pullback.lift_fst]
    · change (c ≫ M) ≫ g = complexProjectiveProductPoint q ≫ g
      rw [Category.assoc, hM₂, ← Category.assoc]
      change (c ≫ pullback.snd x y) ≫ j = _
      rw [show c ≫ pullback.snd x y = b from pullback.lift_snd _ _ _, hb,
        complexProjectiveProductPoint, pullback.lift_snd]

private def subtypeProductHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (S : Set A) (T : Set B) : (S ×ˢ T : Set (A × B)) ≃ₜ S × T where
  toFun q := (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)
  invFun q := ⟨(q.1.val, q.2.val), q.1.property, q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- In the product projective topology this is a homeomorphism with
the product of the two factor point spaces. -/
def complexProjectivePullbackPointHomeomorph :
    projectiveProductComplexPointImage (complexProjectivePullbackMap x y i j hi hj) ≃ₜ
      projectiveComplexPointImage I i × projectiveComplexPointImage J j :=
  (Homeomorph.setCongr (complexProjectivePullbackMap_pointImage x y i j hi hj)).trans
    (subtypeProductHomeomorph _ _)

end

end Uniruledness.AbelianCover
