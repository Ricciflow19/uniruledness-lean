import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Étaleness of the normalization away from the branches
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

theorem branchAlgebra_etale_of_units {A : Type u} [CommRing A] (s : Fin 4 → A)
    (hs : ∀ i, IsUnit (s i)) (hThree : IsUnit (3 : A)) :
    Algebra.Etale A (BranchAlgebra s) := by
  let v : Aˣ := (hs 3).unit
  let a := branchLocalRatio s v
  let e : BranchAlgebra s ≃ₐ[A] CubicRootAlgebra a :=
    branchMixedModelEquiv s (Equiv.refl (Fin 4)) v (hs 3).unit_spec.symm
  have hUnit (i : Fin 3) : IsUnit (a i) := (v⁻¹).isUnit.mul (hs i.castSucc)
  let _ : Algebra.Etale A (CubicRootAlgebra a) := cubicRootAlgebra_etale a hUnit hThree
  exact Algebra.Etale.of_equiv e.symm

theorem branchAlgebra_normal_of_units {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (s : Fin 4 → A) [IsDomain (BranchAlgebra s)]
    (hs : ∀ i, IsUnit (s i)) (hThree : IsUnit (3 : A)) :
    IsIntegrallyClosed (BranchAlgebra s) := by
  let _ : Algebra.Etale A (BranchAlgebra s) := branchAlgebra_etale_of_units s hs hThree
  exact etale_domain_isIntegrallyClosed A (BranchAlgebra s)
    (FaithfulSMul.algebraMap_injective A (BranchAlgebra s))

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxHeartbeats 1500000 in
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
  let _ : Algebra.Etale A (BranchAlgebra s) := branchAlgebra_etale_of_units s hs hThree
  let _ : IsIntegrallyClosed (BranchAlgebra s) :=
    branchAlgebra_normal_of_units (A := A) s hs hThree
  have h : Etale (Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s)))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := @Etale) _ hU.isoSpec.hom,
    ← branchNormalizationChartIso_comp X L U hU s χ]
  infer_instance

end Uniruledness.AbelianCover
