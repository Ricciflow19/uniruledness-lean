import Uniruledness.AbelianCover.AffineFiberPrimesOver
import Uniruledness.AbelianCover.AffineResidueDegree

/-!
# Computing actual residue degrees in affine charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Passing to open immersions of the source and target preserves the
degree of the residue field extension at a point. -/
theorem residueDegree_eq_of_openSquare {V W X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : W ⟶ V) (i : V ⟶ Y) (j : W ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : g ≫ i = j ≫ f) (x : W) :
    f.residueDegree (j x) = g.residueDegree x := by
  have hx : f (j x) = i (g x) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun a : W ⟶ Y => a x) h.symm
  let e := Y.residueFieldCongr hx ≪≫ asIso (i.residueFieldMap (g x))
  let d := asIso (j.residueFieldMap x)
  letI := (f.residueFieldMap (j x)).hom.toAlgebra
  letI := (g.residueFieldMap x).hom.toAlgebra
  change Module.finrank (Y.residueField (f (j x))) (X.residueField (j x)) =
    Module.finrank (V.residueField (g x)) (W.residueField x)
  apply Algebra.finrank_eq_of_equiv_equiv e.commRingCatIsoToRingEquiv d.commRingCatIsoToRingEquiv
  have hc := Scheme.Hom.residueFieldMap_congr h.symm x
  simp only [Scheme.Hom.residueFieldMap_comp] at hc
  have he : e.hom ≫ g.residueFieldMap x = f.residueFieldMap (j x) ≫ d.hom := by
    simpa only [e, d, Iso.trans_hom, asIso_hom, Category.assoc] using hc.symm
  exact congrArg CommRingCat.Hom.hom he

set_option backward.isDefEq.respectTransparency false in
/-- An affine open chart computes the residue degree of an actual
scheme map as the inertia degree of its corresponding prime. -/
theorem affineOpen_residueDegree_eq_inertiaDeg {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (q : Spec Γ(X, f ⁻¹ᵁ U)) :
    letI := (f.app U).hom.toAlgebra
    f.residueDegree (hV.fromSpec q) = q.asIdeal.inertiaDeg Γ(Y, U) := by
  letI := (f.app U).hom.toAlgebra
  calc
    f.residueDegree (hV.fromSpec q) = (Spec.map (f.app U)).residueDegree q :=
      residueDegree_eq_of_openSquare f (Spec.map (f.app U)) hU.fromSpec hV.fromSpec
        (affineFiber_chartSquare f hU hV) q
    _ = q.asIdeal.inertiaDeg Γ(Y, U) := affineScheme_residueDegree_eq_inertiaDeg _ _ q

end

end Uniruledness.AbelianCover
