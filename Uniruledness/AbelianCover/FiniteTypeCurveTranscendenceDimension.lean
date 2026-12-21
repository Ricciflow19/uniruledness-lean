import Uniruledness.AbelianCover.ProperIntegralCurvePrincipalDegree
import Uniruledness.AbelianCover.FinitelyGeneratedDomainNormalizationFinite
import Uniruledness.AbelianCover.AffineChartFieldDegree

/-!
# A finite-type integral scheme with rational curve function field
has dimension at most one
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

set_option maxHeartbeats 9000000 in
/-- By Noether normalization, an affine finite-type domain of
transcendence degree at most one has no point of codimension above one. -/
theorem finiteTypeDomain_coheight_le_one_of_trdeg
    (K A : Type u) [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (h : Algebra.trdeg K A ≤ 1) (p : Spec (CommRingCat.of A)) :
    coheight p ≤ 1 := by
  obtain ⟨n,j,hj,hFinite⟩ := exists_finite_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin n) K
  have hB : Algebra.trdeg K B ≤ 1 := (trdeg_le_of_injective j hj).trans h
  have hn : (n : Cardinal.{u}) ≤ 1 := by
    simpa [B,MvPolynomial.trdeg_of_isDomain] using hB
  have hn' : n ≤ 1 := by exact_mod_cast hn
  let f := Spec.map (CommRingCat.ofHom j.toRingHom)
  letI : IsFinite f := (IsFinite.SpecMap_iff _).mpr hFinite
  have hDimB : ringKrullDim B ≤ (1 : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial (Fin n) K) ≤ _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := K)).mp inferInstance,zero_add,Nat.card_fin]
    exact_mod_cast hn'
  have hq : coheight (f p) ≤ 1 := by
    rw [← idealHeight_eq_coheight]
    letI : (f p).asIdeal.IsPrime := (f p).isPrime
    exact WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans hDimB)
  exact (finiteSchemeMap_coheight_le f p).trans hq

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
variable (g : X ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of any nonempty affine chart into the function
field respects the ground field maps. -/
theorem affineChartFunctionFieldMap_ground {A : CommRingCat.{u}} (j : Spec A ⟶ X)
    [IsOpenImmersion j] [Nonempty (Spec A)] :
    (affineChartFunctionFieldMap j).hom.comp (Spec.preimage (j ≫ g)).hom =
      genericPointGroundMap K g := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map (Spec.preimage (j ≫ g) ≫ affineChartFunctionFieldMap j) =
    Spec.map (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ g))
  rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,affineChartFunctionFieldMap_fromSpec,Spec.map_preimage]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An integral scheme with an open affine-line chart over the field
has function field of transcendence degree exactly one. -/
theorem integralScheme_trdeg_one_of_affineLine
    (j : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :
    letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
    Algebra.trdeg K X.functionField = 1 := by
  let A := Polynomial K
  let F := X.functionField
  letI : Algebra K F := (genericPointGroundMap K g).toAlgebra
  letI : Algebra A F := (affineChartFunctionFieldMap j).hom.toAlgebra
  letI : IsFractionRing A F := affineChartFunctionFieldMap_isFractionRing j
  letI : IsScalarTower K A F := IsScalarTower.of_algebraMap_eq' (by
    have h := affineChartFunctionFieldMap_ground K g j
    rw [hj,Spec.preimage_map] at h
    exact h.symm)
  letI : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have h := trdeg_add_eq K A (A := F)
  rw [Polynomial.trdeg_of_isDomain,trdeg_eq_zero,add_zero] at h
  exact h.symm

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an integral scheme locally of finite type over a field,
transcendence degree at most one gives the intrinsic curve dimension bound. -/
theorem integralFiniteTypeScheme_coheight_le_one_of_trdeg [LocallyOfFiniteType g]
    (h : letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
      Algebra.trdeg K X.functionField ≤ 1) (x : X) : coheight x ≤ 1 := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hRange : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨p,rfl⟩ := hRange
  let A := Γ(X,U)
  let j := hU.fromSpec
  letI : Nonempty U := ⟨⟨hU.fromSpec p,hx⟩⟩
  letI : Nonempty (Spec A) := ⟨p⟩
  letI : Algebra K A := (Spec.preimage (j ≫ g)).hom.toAlgebra
  have hLoc : LocallyOfFiniteType (Spec.map (Spec.preimage (j ≫ g))) := by
    rw [Spec.map_preimage]
    infer_instance
  letI : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLoc)
  letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
  letI : Algebra A X.functionField := (affineChartFunctionFieldMap j).hom.toAlgebra
  letI : IsScalarTower K A X.functionField :=
    IsScalarTower.of_algebraMap_eq' (affineChartFunctionFieldMap_ground K g j).symm
  have hA : Algebra.trdeg K A ≤ 1 :=
    (trdeg_le_of_injective (IsScalarTower.toAlgHom K A X.functionField)
      (affineChartFunctionFieldMap_injective j)).trans h
  rw [coheight_eq_of_isOpenImmersion j]
  exact finiteTypeDomain_coheight_le_one_of_trdeg K A hA p

/-- Any integral finite-type compactification of an actual affine
line is of dimension at most one. -/
theorem integralFiniteTypeScheme_coheight_le_one_of_affineLine [LocallyOfFiniteType g]
    (j : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :
    ∀ x : X, coheight x ≤ 1 :=
  integralFiniteTypeScheme_coheight_le_one_of_trdeg K g
    (integralScheme_trdeg_one_of_affineLine K g j hj).le

end

end Uniruledness.AbelianCover
