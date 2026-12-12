import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Uniruledness.AbelianCover.AffineQuotientBaseChange

/-!
# The ideal sheaf of an affine principal quotient
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ideal of a principal quotient on its target affine scheme has
the same generator under the Γ–Spec coordinate isomorphism. -/
theorem affinePrincipalQuotient_topIdeal (R : CommRingCat.{u}) (r : R) :
    let I : Ideal R := Ideal.span {r}
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    q.ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ =
      Ideal.span {(Scheme.ΓSpecIso R).inv r} := by
  let I : Ideal R := Ideal.span {r}
  let S := CommRingCat.of (R ⧸ I)
  let g : R ⟶ S := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let q := Spec.map g
  let e := Scheme.ΓSpecIso R
  let e' := Scheme.ΓSpecIso S
  let U : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top (Spec R)⟩
  letI : QuasiCompact q := inferInstanceAs (QuasiCompact (Spec.map g))
  change q.ker.ideal U = Ideal.span {e.inv r}
  rw [q.ker_apply U]
  ext y
  have h : e.inv ≫ q.appTop = g ≫ e'.inv := (Scheme.ΓSpecIso_inv_naturality g).symm
  have hy := ConcreteCategory.congr_hom h (e.hom y)
  change q.appTop (e.inv (e.hom y)) = e'.inv (g (e.hom y)) at hy
  rw [e.hom_inv_id_apply] at hy
  have hMem : q.appTop y = 0 ↔ e.hom y ∈ I := by
    rw [hy, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e'.inv).injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  change q.appTop y = 0 ↔ y ∈ Ideal.span {e.inv r}
  rw [hMem]
  change e.hom y ∈ Ideal.span {r} ↔ y ∈ Ideal.span {e.inv r}
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e.inv a, by simpa only [map_mul, e.hom_inv_id_apply] using congrArg (fun z : R => e.inv z) ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨e.hom a, by simpa only [map_mul, e.inv_hom_id_apply] using congrArg (fun z => e.hom z) ha⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling a principal affine equation back by a ring map sends its
generator to the image of that equation. -/
theorem affinePrincipalQuotient_topIdeal_comap {A B : CommRingCat.{u}} (f : A ⟶ B) (r : A) :
    let I : Ideal A := Ideal.span {r}
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (q.ker.comap (Spec.map f)).ideal ⟨⊤, isAffineOpen_top (Spec B)⟩ =
      Ideal.span {(Scheme.ΓSpecIso B).inv (f r)} := by
  let I : Ideal A := Ideal.span {r}
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let e := affineQuotientPullbackIso f I
  letI : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hK : q.ker.comap (Spec.map f) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f.hom)))).ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← Scheme.Hom.ker_comp_of_isIso e.hom, affineQuotientPullbackIso_hom_fst]
  have hI : I.map f.hom = Ideal.span {f r} := by
    change (Ideal.span {r}).map f.hom = _
    rw [Ideal.map_span, Set.image_singleton]
  change (q.ker.comap (Spec.map f)).ideal ⟨⊤, isAffineOpen_top (Spec B)⟩ = _
  rw [hK, hI]
  exact affinePrincipalQuotient_topIdeal B (f r)

end Uniruledness.AbelianCover
