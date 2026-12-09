import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Étaleness of the normalization away from the branches
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- Over a normal affine open on which all branch sections are units, the
normalization morphism is étale. -/
theorem branchNormalization_etale_offBranches (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [IsIntegrallyClosed Γ(X, U)] (s : Fin 4 → Γ(X, U)) (hs : ∀ i, IsUnit (s i))
    (hThree : IsUnit (3 : Γ(X, U)))
    (χ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L) :
    Etale (fieldNormalizationMap X L ∣_ U) := by
  let A := Γ(X, U)
  let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsDomain (BranchAlgebra s) := branchAlgebra_isDomain s χ
  let v : Aˣ := (hs 3).unit
  let a := branchLocalRatio s v
  let P := CubicRootAlgebra a
  let e : BranchAlgebra s ≃ₐ[A] P :=
    branchMixedModelEquiv s (Equiv.refl (Fin 4)) v (hs 3).unit_spec.symm
  let _ : IsDomain P := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hUnit (i : Fin 3) : IsUnit (a i) := (v⁻¹).isUnit.mul (hs i.castSucc)
  let _ : Algebra.Etale A P := cubicRootAlgebra_etale a hUnit hThree
  let _ : IsIntegrallyClosed P :=
    etale_domain_isIntegrallyClosed A P (FaithfulSMul.algebraMap_injective A P)
  let _ : IsIntegrallyClosed (BranchAlgebra s) := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  let _ : Algebra.Etale A (BranchAlgebra s) := Algebra.Etale.of_equiv e.symm
  have h : Etale (Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s)))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := @Etale) _ hU.isoSpec.hom,
    ← branchNormalizationChartIso_comp X L U hU s χ]
  infer_instance

end Uniruledness.AbelianCover
