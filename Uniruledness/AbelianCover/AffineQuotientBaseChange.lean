import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Base change of an affine quotient by an ideal
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable {A B : CommRingCat.{u}} (f : A ⟶ B) (I : Ideal A)

private abbrev baseQuotient := CommRingCat.ofHom (Ideal.Quotient.mk I)

private abbrev targetQuotient :=
  CommRingCat.ofHom (Ideal.Quotient.mk (I.map f.hom))

private abbrev quotientMap :=
  CommRingCat.ofHom (Ideal.quotientMap (I := I) (I.map f.hom) f.hom Ideal.le_comap_map)

private theorem quotientSquare : f ≫ targetQuotient f I = baseQuotient I ≫ quotientMap f I := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change Ideal.Quotient.mk (I.map f.hom) (f x) =
    Ideal.quotientMap (I := I) (I.map f.hom) f.hom Ideal.le_comap_map (Ideal.Quotient.mk I x)
  exact (Ideal.quotientMap_mk (J := I) (I := I.map f.hom) (x := x)).symm

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
private def quotientPushoutIso :
    CommRingCat.of (B ⧸ I.map f.hom) ≅ pushout f (baseQuotient I) := by
  let q := baseQuotient I
  let q' := targetQuotient f I
  let f' := quotientMap f I
  let b := pushout.inl f q
  let a := pushout.inr f q
  have hKill : ∀ x ∈ I.map f.hom, b x = 0 := by
    have h : I.map f.hom ≤ RingHom.ker b.hom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change b (f x) = 0
      have hEq : b (f x) = a (q x) :=
        ConcreteCategory.congr_hom (pushout.condition (f := f) (g := q)) x
      rw [hEq, show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    exact fun x hx => h hx
  let toPushout := CommRingCat.ofHom (Ideal.Quotient.lift (I.map f.hom) b.hom hKill)
  let fromPushout := pushout.desc q' f' (quotientSquare f I)
  have hLift : q' ≫ toPushout = b := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl
  have hLeft : b ≫ fromPushout = q' := pushout.inl_desc _ _ _
  have hRight : a ≫ fromPushout = f' := pushout.inr_desc _ _ _
  refine ⟨toPushout, fromPushout, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fromPushout (toPushout (q' y)) = q' y
    exact (congrArg fromPushout (ConcreteCategory.congr_hom hLift y)).trans
      (ConcreteCategory.congr_hom hLeft y)
  · apply pushout.hom_ext
    · rw [← Category.assoc, hLeft, hLift, Category.comp_id]
    · rw [← Category.assoc, hRight, Category.comp_id]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change toPushout (f' (q y)) = a (q y)
      have hEval : q' (f y) = f' (q y) :=
        ConcreteCategory.congr_hom (quotientSquare f I) y
      rw [← hEval]
      exact (ConcreteCategory.congr_hom hLift (f y)).trans
        (ConcreteCategory.congr_hom (pushout.condition (f := f) (g := q)) y)

/-- On affine spectra, pulling back a closed quotient extends its
defining ideal along the coefficient map. -/
def affineQuotientPullbackIso :
    Spec (CommRingCat.of (B ⧸ I.map f.hom)) ≅
      pullback (Spec.map f) (Spec.map (baseQuotient I)) :=
  Scheme.Spec.mapIso (quotientPushoutIso f I).symm.op ≪≫
    (isPullback_SpecMap_pushout f (baseQuotient I)).isoPullback

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of the affine quotient pullback is the
quotient by the extended ideal. -/
theorem affineQuotientPullbackIso_hom_fst :
    (affineQuotientPullbackIso f I).hom ≫ pullback.fst _ _ = Spec.map (targetQuotient f I) := by
  let h := isPullback_SpecMap_pushout f (baseQuotient I)
  change (Spec.map (quotientPushoutIso f I).inv ≫ h.isoPullback.hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, h.isoPullback_hom_fst, ← Spec.map_comp]
  exact congrArg Spec.map (pushout.inl_desc _ _ _)

end

end Uniruledness.AbelianCover
