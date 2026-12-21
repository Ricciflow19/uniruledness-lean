import Uniruledness.AbelianCover.ToricOneOneCechKernel
import Uniruledness.AbelianCover.ComplexificationKernelComparison
import Uniruledness.AbelianCover.ToricNefBasisWallPeriods
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The real (1,1) space and the complete Kähler cone of the actual toric seed
-/

namespace Uniruledness.AbelianCover

open Complex TensorProduct Uniruledness.AppendixA
open scoped BigOperators TensorProduct

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev R := Fin 3 → ℝ
private abbrev C := toricComplexVertexChart
private abbrev A := holomorphicAtlasDerivative C
private abbrev Forms := realOneOneChartForms C A
private abbrev Classes := realOneOneChartClasses C A

local instance toricOneOneClosedAddCommGroup :
    AddCommGroup ↥(closedChartTwoForms C A) := Submodule.addCommGroup _
local instance toricOneOneFormsAddCommGroup : AddCommGroup ↥Forms := Submodule.addCommGroup _
local instance toricOneOneClassesAddCommGroup : AddCommGroup ↥Classes := Submodule.addCommGroup _

private def classMap : Forms →ₗ[ℝ] Classes where
  toFun u := ⟨Submodule.Quotient.mk u.val,⟨u.val,u.property,rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem classMap_surjective : Function.Surjective classMap := by
  intro a
  obtain ⟨u,hu,h⟩ := a.property
  exact ⟨⟨u,hu⟩,Subtype.ext h⟩

private theorem complexification_mk_injective {W : Type*} [AddCommGroup W] [Module ℝ W] :
    Function.Injective (TensorProduct.mk ℝ ℂ W 1) := by
  let r := TensorProduct.map Complex.reCLM.toLinearMap (LinearMap.id : W →ₗ[ℝ] W)
  let L := (TensorProduct.lid ℝ W).toLinearMap.comp r
  have h (w : W) : L (TensorProduct.mk ℝ ℂ W 1 w) = w := by
    simp [L,r,TensorProduct.mk_apply,TensorProduct.map_tmul,TensorProduct.lid_tmul]
  exact Function.LeftInverse.injective h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual real (1,1) classes have dimension at most three. The
complexified comparison factors through the three Laurent coordinates. -/
theorem toricRealOneOne_finrank_le_three :
    FiniteDimensional ℝ Classes ∧ Module.finrank ℝ Classes ≤ 3 := by
  let F := complexComparisonExtension toricOneOneCotangentCoordinates
  obtain ⟨q,hq⟩ := exists_complexification_image_surjection toricOneOneCotangentCoordinates classMap classMap_surjective
    (fun u v h => by
      obtain ⟨hu,hv⟩ := toricOneOneCotangentCoordinates_kernel u v h
      exact ⟨Subtype.ext ((Submodule.Quotient.mk_eq_zero (exactChartTwoForms C A)).mpr hu),
        Subtype.ext ((Submodule.Quotient.mk_eq_zero (exactChartTwoForms C A)).mpr hv)⟩)
  have hq' : Function.Surjective (q : F.range →ₗ[ℂ] ℂ ⊗[ℝ] Classes) := hq
  obtain ⟨e,he⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq')
  have hE : Function.Injective e := (show Function.RightInverse e q from LinearMap.ext_iff.mp he).injective
  let L : ℂ ⊗[ℝ] Classes →ₗ[ℂ] V := F.range.subtype.comp e
  have hL : Function.Injective L := F.range.subtype_injective.comp hE
  let eReal : Classes →ₗ[ℝ] V := (L.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ Classes 1)
  have hFinite : FiniteDimensional ℝ Classes := FiniteDimensional.of_injective eReal
    (hL.comp complexification_mk_injective)
  letI : FiniteDimensional ℝ Classes := hFinite
  have hRank := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_baseChange,Module.finrank_pi_fintype] at hRank
  simpa using And.intro hFinite hRank

private theorem basisClass_mem (k : Fin 3) : toricNefBasisChernClass k ∈ Classes := by
  refine ⟨toricNefBasisChernForm k,?_,rfl⟩
  exact (realOneOneChartForms C A).smul_mem _ (toricNefBasisForm_mem_realOneOne k)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private def basisMap : R →ₗ[ℝ] Classes where
  toFun a := ⟨∑ k : Fin 3, a k • toricNefBasisChernClass k, (Classes).sum_mem
    (fun k _ => Classes.smul_mem _ (basisClass_mem k))⟩
  map_add' a b := by
    apply Subtype.ext
    change (∑ k : Fin 3, (a k + b k) • toricNefBasisChernClass k) =
      (∑ k : Fin 3, a k • toricNefBasisChernClass k) + ∑ k : Fin 3, b k • toricNefBasisChernClass k
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by
    apply Subtype.ext
    change (∑ k : Fin 3, (r * a k) • toricNefBasisChernClass k) =
      r • (∑ k : Fin 3, a k • toricNefBasisChernClass k)
    simp only [mul_smul,Finset.smul_sum]

private theorem basisMap_injective : Function.Injective basisMap :=
  fun a b h => toricNefBasisChernClass_combination_injective (congrArg Subtype.val h)

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricRealOneOne_finrank_eq_three : Module.finrank ℝ Classes = 3 := by
  obtain ⟨hFinite,hUpper⟩ := toricRealOneOne_finrank_le_three
  letI := hFinite
  have hLower := LinearMap.finrank_le_finrank_of_injective basisMap_injective
  rw [Module.finrank_pi_fintype] at hLower
  exact le_antisymm hUpper (by simpa using hLower)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- P, Q and H form a real basis of the entire real closed (1,1)
de Rham subspace of the toric seed. -/
def toricRealOneOneCoordinates : R ≃ₗ[ℝ] Classes := by
  letI := toricRealOneOne_finrank_le_three.1
  exact LinearEquiv.ofBijective basisMap ⟨basisMap_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := basisMap) (by
      rw [toricRealOneOne_finrank_eq_three,Module.finrank_pi_fintype]
      simp)).mp basisMap_injective⟩

/-- Every Kähler class, with no extra assumption on its representative,
lies in the strict positive octant of the actual Cartier basis. -/
theorem toricRealKahlerCone_eq_positiveOctant (a : AtlasDeRhamTwo C A) :
    a ∈ kahlerChartClasses C A ↔ ∃ v : R, (∀ k, 0 < v k) ∧
      a = ∑ k : Fin 3, v k • toricNefBasisChernClass k := by
  constructor
  · intro h
    let q : Classes := ⟨a,kahlerChartClasses_subset_realOneOneChartClasses C A h⟩
    let v := toricRealOneOneCoordinates.symm q
    have hv : ∑ k : Fin 3, v k • toricNefBasisChernClass k = a :=
      congrArg Subtype.val (toricRealOneOneCoordinates.apply_symm_apply q)
    have hK : (∑ k : Fin 3, v k • toricNefBasisChernClass k) ∈ kahlerChartClasses C A := hv.symm ▸ h
    exact ⟨v,(toricNefBasisChernClass_combination_mem_kahler_iff v).mp hK,hv.symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact toricNefBasisChernClass_positiveCombination_mem_kahler v hv

end
end Uniruledness.AbelianCover
