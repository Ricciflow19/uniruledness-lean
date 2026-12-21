import Uniruledness.AbelianCover.ProperNormalCurvePrincipalDegree
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Residue fields at closed points over an algebraically closed field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
  (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g] (x : X)

set_option backward.isDefEq.respectTransparency false in
/-- The residue field of a closed point of a scheme locally of finite
type over a field is finite-dimensional over that field, via the
ground field map of the stalk. -/
theorem closedPoint_residueField_finiteDimensional (hx : IsClosed ({x} : Set X)) :
    letI : Algebra K (X.presheaf.stalk x) := (stalkGroundMap K g x).toAlgebra
    FiniteDimensional K (IsLocalRing.ResidueField (X.presheaf.stalk x)) := by
  let R := X.presheaf.stalk x
  let A := IsLocalRing.ResidueField R
  letI : Algebra K R := (stalkGroundMap K g x).toAlgebra
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace g
  letI : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hx
  have hc : Spec.map (CommRingCat.ofHom (algebraMap K A)) = X.fromSpecResidueField x ≫ g := by
    change Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      (Spec.map (X.residue x) ≫ X.fromSpecStalk x) ≫ g
    rw [Category.assoc, ← Spec.map_preimage (X.fromSpecStalk x ≫ g), ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp (stalkGroundMap K g x))) = _
    rfl
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [hc]
    infer_instance
  have hf : (algebraMap K A).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  have hFinite : (algebraMap K A).Finite := RingHom.finite_of_algHom_finiteType_of_isJacobsonRing
    (algebraMap K A) (RingHom.id A) (by simpa using hf)
  exact RingHom.finite_algebraMap.mp hFinite

/-- For an algebraically closed ground field the ground-field map of
the residue field at a closed point is bijective. -/
theorem closedPoint_residueField_ground_bijective [IsAlgClosed K] (hx : IsClosed ({x} : Set X)) :
    letI : Algebra K (X.presheaf.stalk x) := (stalkGroundMap K g x).toAlgebra
    Function.Bijective (algebraMap K (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
  letI : Algebra K (X.presheaf.stalk x) := (stalkGroundMap K g x).toAlgebra
  letI : FiniteDimensional K (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    closedPoint_residueField_finiteDimensional K g x hx
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Consequently its residue field has ground-field dimension one. -/
theorem closedPoint_residueField_finrank_one [IsAlgClosed K] (hx : IsClosed ({x} : Set X)) :
    letI : Algebra K (X.presheaf.stalk x) := (stalkGroundMap K g x).toAlgebra
    Module.finrank K (IsLocalRing.ResidueField (X.presheaf.stalk x)) = 1 := by
  letI : Algebra K (X.presheaf.stalk x) := (stalkGroundMap K g x).toAlgebra
  let e := LinearEquiv.ofBijective (Algebra.linearMap K (IsLocalRing.ResidueField (X.presheaf.stalk x)))
    (closedPoint_residueField_ground_bijective K g x hx)
  exact e.finrank_eq.symm.trans (Module.finrank_self K)

set_option backward.isDefEq.respectTransparency false in
/-- The geometric residue degree over an algebraically closed ground
field is one at every closed point. -/
theorem closedPoint_geometric_residueDegree_one [IsAlgClosed K] (hx : IsClosed ({x} : Set X)) :
    g.residueDegree x = 1 := by
  let R := X.presheaf.stalk x
  letI : Algebra K R := (stalkGroundMap K g x).toAlgebra
  let A := IsLocalRing.ResidueField R
  let b := (Spec.preimage ((Spec (CommRingCat.of K)).fromSpecStalk (g x))).hom
  have hb : (g.stalkMap x).hom.comp b = stalkGroundMap K g x := by
    have hh : CommRingCat.ofHom b ≫ g.stalkMap x =
        CommRingCat.ofHom (stalkGroundMap K g x) := by
      apply Spec.map_injective
      change Spec.map (Spec.preimage ((Spec (CommRingCat.of K)).fromSpecStalk (g x)) ≫ g.stalkMap x) =
        Spec.map (Spec.preimage (X.fromSpecStalk x ≫ g))
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact congrArg CommRingCat.Hom.hom hh
  have hfactor : (g.residueFieldMap x).hom.comp ((IsLocalRing.residue _).comp b) =
      algebraMap K A := by
    -- Congruence of the residue maps with the stalk map gives the factorization.
    ext a
    change (g.residueFieldMap x) (IsLocalRing.residue _ (b a)) =
      X.residue x (stalkGroundMap K g x a)
    have hr := congrArg (fun m : (Spec (CommRingCat.of K)).presheaf.stalk (g x) ⟶ X.residueField x =>
      m (b a)) (Scheme.residue_residueFieldMap g x)
    exact hr.trans (congrArg (X.residue x) (DFunLike.congr_fun hb a))
  have hsurj : Function.Surjective (g.residueFieldMap x) := by
    intro y
    obtain ⟨a,ha⟩ := (closedPoint_residueField_ground_bijective K g x hx).surjective y
    exact ⟨IsLocalRing.residue _ (b a),(DFunLike.congr_fun hfactor a).trans ha⟩
  let L := (Spec (CommRingCat.of K)).residueField (g x)
  letI : Algebra L (X.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  let e := LinearEquiv.ofBijective (Algebra.linearMap L (X.residueField x))
    ⟨(g.residueFieldMap x).hom.injective,hsurj⟩
  exact e.finrank_eq.symm.trans (Module.finrank_self L)

end

end Uniruledness.AbelianCover
