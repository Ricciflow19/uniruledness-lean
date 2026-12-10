import Uniruledness.AbelianCover.NormalizationCotangentRationalMap
import Uniruledness.AbelianCover.SchemeAffineChartSectionAlgebra
import Uniruledness.AbelianCover.ExplicitComplexKummerCover

/-!
# The coefficient field of the actual rational differential module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K]
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ground-ring map in the normalization field can be read from
any nonempty affine chart with its given ground algebra. -/
theorem normalizationFieldGroundHom_chart (A : CommRingCat.{u}) [Algebra K A] [Nonempty (Spec A)]
    (j : Spec A ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    normalizationFieldGroundHom K X L f =
      CommRingCat.ofHom (algebraMap K A) ≫ affineChartFunctionFieldMap j ≫
        CommRingCat.ofHom (algebraMap X.functionField L) := by
  let U := j ''ᵁ (⊤ : (Spec A).Opens)
  let c := extensionGenericMap X L
  letI : Nonempty U := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Spec A))
    exact ⟨⟨j x, ⟨x, trivial, rfl⟩⟩⟩
  have hc : c (IsLocalRing.closedPoint L) ∈ U := by
    rw [extensionGenericMap_apply]
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have he := Scheme.preimage_eq_top_of_closedPoint_mem c hc
  let h : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ c ⁻¹ᵁ U := he.ge
  have hC : c.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom =
      X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) := by
    have hMap : homOfLE h = eqToHom he.symm := Subsingleton.elim _ _
    unfold Scheme.Hom.appLE
    rw [hMap, Category.assoc]
    exact (Scheme.germ_stalkClosedPointTo c U hc).symm.trans
      (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (algebraMap X.functionField L)) U hc)
  have hU : schemeSectionsGroundHom K f U =
      CommRingCat.ofHom (algebraMap K A) ≫ (affineChartCoordinates j).hom :=
    schemeSectionsGroundHom_chart K f A j hj
  have hGround : normalizationFieldGroundHom K X L f =
      schemeSectionsGroundHom K f U ≫ c.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom := by
    simp only [normalizationFieldGroundHom, schemeSectionsGroundHom, Category.assoc,
      Scheme.Hom.appLE_comp_appLE_assoc, c]
  rw [hGround, hC, hU, affineChartFunctionFieldMap] <;> simp only [Category.assoc] <;> rfl

variable (k : Type u) [Field k] [CharZero k]

local instance comparisonToricIntegral : IsIntegral (toricScheme k) := toricScheme_isIntegral k

/-- The actual rational normalization ground map agrees with the
coefficient map used in the Kummer field and character formulas. -/
theorem normalizationFieldGroundHom_explicitKummer :
    (normalizationFieldGroundHom k (toricScheme k) (KummerField (hBranchRatio k)) (toricStructureMap k)).hom =
      (algebraMap (toricScheme k).functionField (KummerField (hBranchRatio k))).comp (hBranchGroundFieldMap k) := by
  rw [normalizationFieldGroundHom_chart k (toricScheme k) (KummerField (hBranchRatio k))
    (toricStructureMap k) (CommRingCat.of (MvPolynomial (Fin 3) k)) (hBranchPolynomialChart k 0)
    (hBranchPolynomialChart_comp k 0)] <;> rfl

end

end Uniruledness.AbelianCover
