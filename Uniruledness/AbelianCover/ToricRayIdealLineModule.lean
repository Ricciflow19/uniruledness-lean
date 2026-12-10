import Uniruledness.AbelianCover.StructureModuleFrameScalars
import Uniruledness.AbelianCover.ToricRayIdealCartierTransition
import Uniruledness.AbelianCover.ToricRayIdealChartFrames
import Uniruledness.AppendixA.ToricCocycleDescent

/-!
# The actual toric boundary ideal as a Cartier line module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K]

local instance rayIdealLineMaximalChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

local instance rayIdealLineFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricRayIdealFaceFrame_scalar (a : Fin 6) (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) :
    let k := toricFaceInclusion K s
    let I := rayBoundaryIdeal K a
    let A := CommRingCat.of (ChartRing K s.val)
    let E := restrictChartFrame K (toricRayIdealChartFrames K a) i s hi
    structureModuleHomScalar (faceScheme K s.val)
      (E.inv ≫ (Scheme.Modules.restrictFunctor k).map (kernel.ι (pushforwardUnitMap I.subschemeι)) ≫
        (Scheme.Modules.restrictUnitIso k).hom) = (Scheme.ΓSpecIso A).inv (rayEquation K hi a) := by
  let f := faceMap K hi
  letI : IsOpenImmersion f := faceMap_isOpenImmersion K (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  let g := maximalChartInclusion K i
  let k := toricFaceInclusion K s
  let h := faceMap_comp_maximalChartInclusion K s i hi
  let I := rayBoundaryIdeal K a
  let M := closedSubschemeIdealModule I
  let p : M ⟶ structureModule (toricScheme K) := kernel.ι (pushforwardUnitMap I.subschemeι)
  let E := restrictionFactorization f g k h M ≪≫ restrictFrame f (toricRayIdealChartFrames K a i)
  let A := CommRingCat.of (ChartRing K (chartFacets i))
  let B := CommRingCat.of (ChartRing K s.val)
  let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let ρ : A ⟶ B := CommRingCat.ofHom (restrictChartRing K hi).toRingHom
  change structureModuleHomScalar (faceScheme K s.val)
    (E.inv ≫ (Scheme.Modules.restrictFunctor k).map p ≫ (Scheme.Modules.restrictUnitIso k).hom) = _
  rw [restrictionFactorization_frame_scalar f g k h p (toricRayIdealChartFrames K a i)]
  rw [toricRayIdealChartFrames_scalar K a i]
  have hρ : f.appTop ((Scheme.ΓSpecIso A).inv r) = (Scheme.ΓSpecIso B).inv (ρ r) :=
    (congrArg (fun d : A ⟶ Γ(Spec B, ⊤) => d r) (Scheme.ΓSpecIso_inv_naturality ρ)).symm
  rw [hρ]
  change (Scheme.ΓSpecIso B).inv (restrictChartRing K hi r) = _
  rw [restrictChartRing_rayEquation]

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine frames of the actual defining ideal have the cocycle of
the negative toric boundary divisor. -/
theorem toricRayIdealChartFrames_cocycle (a : Fin 6) :
    maximalChartFramesCocycle K (toricRayIdealChartFrames K a) =
      divisorUnitCocycle K (-boundaryDivisor a) := by
  refine toricUnitCocycle_ext K ?_
  intro i j
  rw [maximalChartFramesCocycle_unit_eq_changeFrame]
  let s := overlapFace i j
  let X := faceScheme K s.val
  let k := toricFaceInclusion K s
  let F := toricRayIdealChartFrames K a
  let hi : s.val ⊆ chartFacets i := Finset.inter_subset_left
  let hj : s.val ⊆ chartFacets j := Finset.inter_subset_right
  let A := CommRingCat.of (ChartRing K s.val)
  let u := divisorTransition K (-boundaryDivisor a) hi hj
  let e₀ := restrictChartFrame K F i s hi
  let e₁ := restrictChartFrame K F j s hj
  let I := rayBoundaryIdeal K a
  let p := (Scheme.Modules.restrictFunctor k).map (kernel.ι (pushforwardUnitMap I.subschemeι)) ≫
    (Scheme.Modules.restrictUnitIso k).hom
  letI : IsIntegral X := faceScheme_isIntegral K s.val
  let uΓ : (Γ(X, ⊤))ˣ := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom u
  have h₀ : structureModuleHomScalar X (e₀.inv ≫ p) = (Scheme.ΓSpecIso A).inv (rayEquation K hi a) := by
    simpa only [e₀, F, p, Category.assoc] using toricRayIdealFaceFrame_scalar K a i s hi
  have h₁ : structureModuleHomScalar X (e₁.inv ≫ p) = (Scheme.ΓSpecIso A).inv (rayEquation K hj a) := by
    simpa only [e₁, F, p, Category.assoc] using toricRayIdealFaceFrame_scalar K a j s hj
  have hr : structureModuleHomScalar X (e₀.inv ≫ p) ≠ 0 := by
    rw [h₀]
    intro he
    have hZero : rayEquation K hi a ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
    exact hZero ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).injective
      (by simpa only [map_zero] using he))
  have hR : Function.Injective fun b : Γ(X, ⊤) => b * structureModuleHomScalar X (e₀.inv ≫ p) :=
    fun _ _ he => mul_right_cancel₀ hr he
  have hMul : structureModuleHomScalar X (e₁.inv ≫ p) =
      (↑uΓ : Γ(X, ⊤)) * structureModuleHomScalar X (e₀.inv ≫ p) := by
    rw [h₀, h₁]
    change (Scheme.ΓSpecIso A).inv (rayEquation K hj a) =
      (Scheme.ΓSpecIso A).inv (u : A) * (Scheme.ΓSpecIso A).inv (rayEquation K hi a)
    rw [← map_mul, toricRayIdealCartierTransition]
  have hU := structureModuleFrameTransition_of_scalar p e₀ e₁ uΓ hR hMul
  change Units.map (Scheme.ΓSpecIso A).hom.hom.toMonoidHom
    (structureModuleIsoUnit X (e₁.symm ≪≫ e₀)) = u
  rw [hU]
  apply Units.ext
  exact (Scheme.ΓSpecIso A).inv_hom_id_apply (u : A)

/-- The defining ideal of a toric ray boundary is the Cartier line
module of the negative boundary divisor. -/
def toricRayIdeal_lineModuleIso (a : Fin 6) :
    closedSubschemeIdealModule (rayBoundaryIdeal K a) ≅
      cocycleGluedModule K (divisorUnitCocycle K (-boundaryDivisor a)) :=
  maximalChartFrames_isoGluedModule K (toricRayIdealChartFrames K a) ≪≫
    eqToIso (congrArg (cocycleGluedModule K) (toricRayIdealChartFrames_cocycle K a))

end

end Uniruledness.AbelianCover
