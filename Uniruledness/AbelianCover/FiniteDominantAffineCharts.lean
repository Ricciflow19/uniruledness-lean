import Uniruledness.AbelianCover.DominantFunctionFieldPullback
import Uniruledness.AppendixA.AffineChartRegularFunctions

/-!
# The pullback of an affine chart along a finite dominant scheme map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  {A : CommRingCat.{u}} (i : Spec A ⟶ Y) [IsOpenImmersion i] [Nonempty (Spec A)]

/-- The affine target open represented by the chart. -/
abbrev finiteChartTargetOpen : Y.Opens := i ''ᵁ ⊤

theorem finiteChartTargetOpen_nonempty : Nonempty (finiteChartTargetOpen i) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Spec A))
  exact ⟨⟨i p, ⟨p, trivial, rfl⟩⟩⟩

theorem finiteChartTargetOpen_isAffine : IsAffineOpen (finiteChartTargetOpen i) := by
  rw [finiteChartTargetOpen, Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange i

/-- Pulling back the affine open along a finite morphism gives an affine open. -/
theorem finiteChartSourceOpen_isAffine :
    IsAffineOpen (f ⁻¹ᵁ finiteChartTargetOpen i) :=
  (finiteChartTargetOpen_isAffine i).preimage f

theorem finiteChartSourceOpen_nonempty :
    Nonempty (f ⁻¹ᵁ finiteChartTargetOpen i) := by
  letI := finiteChartTargetOpen_nonempty i
  exact dominant_preimage_nonempty f _

/-- The coordinate ring of the inverse image affine open. -/
abbrev finiteChartSourceRing : CommRingCat.{u} :=
  Γ(X, f ⁻¹ᵁ finiteChartTargetOpen i)

/-- The affine source chart obtained from the inverse image open. -/
def finiteChartSourceInclusion : Spec (finiteChartSourceRing f i) ⟶ X :=
  (finiteChartSourceOpen_isAffine f i).fromSpec

instance finiteChartSourceInclusion_isOpenImmersion :
    IsOpenImmersion (finiteChartSourceInclusion f i) := by
  unfold finiteChartSourceInclusion
  infer_instance

/-- The coordinate homomorphism of the finite map in the two affine charts. -/
def finiteChartRingMap : A ⟶ finiteChartSourceRing f i :=
  (affineChartCoordinates i).hom ≫ f.app (finiteChartTargetOpen i)

theorem finiteChartRingMap_injective : Function.Injective (finiteChartRingMap f i) := by
  letI := finiteChartTargetOpen_nonempty i
  exact (dominant_app_injective f _).comp
    (ConcreteCategory.bijective_of_isIso (affineChartCoordinates i).hom).injective

theorem finiteChartRingMap_finite : (finiteChartRingMap f i).hom.Finite := by
  unfold finiteChartRingMap
  rw [CommRingCat.hom_comp]
  exact (IsFinite.finite_app f _ (finiteChartTargetOpen_isAffine i)).comp
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (affineChartCoordinates i).hom).surjective)

set_option backward.isDefEq.respectTransparency false in
/-- The affine chart square is the actual coordinate description of the finite morphism. -/
theorem finiteChartSourceInclusion_comp :
    finiteChartSourceInclusion f i ≫ f = Spec.map (finiteChartRingMap f i) ≫ i := by
  unfold finiteChartSourceInclusion finiteChartRingMap
  rw [Spec.map_comp, Category.assoc, affineChartCoordinates_fromSpec i (finiteChartTargetOpen_isAffine i)]
  simpa only [Scheme.Hom.appLE_eq_app] using
    (IsAffineOpen.SpecMap_appLE_fromSpec f (finiteChartTargetOpen_isAffine i)
      (finiteChartSourceOpen_isAffine f i) le_rfl).symm

set_option backward.isDefEq.respectTransparency false in
theorem finiteChartSourceInclusion_range :
    Set.range (finiteChartSourceInclusion f i) = (f ⁻¹ᵁ finiteChartTargetOpen i : X.Opens) := by
  exact (finiteChartSourceOpen_isAffine f i).range_fromSpec

/-- The inverse image affine chart has a nonzero domain as coordinate ring. -/
theorem finiteChartSourceRing_isDomain : IsDomain (finiteChartSourceRing f i) := by
  letI := finiteChartSourceOpen_nonempty f i
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The generic germ of a section of an affine open agrees with the
function-field coordinate map for that open's canonical affine chart. -/
theorem affineOpen_fromSpec_functionFieldMap {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] [Nonempty (Spec Γ(X, U))] :
    affineChartFunctionFieldMap hU.fromSpec = X.germToFunctionField U := by
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [affineChartFunctionFieldMap_fromSpec]
  exact (hU.fromSpecStalk_eq_fromSpecStalk hη).symm

set_option backward.isDefEq.respectTransparency false in
/-- On the function field the finite affine chart map is the pullback
along the actual dominant scheme morphism. -/
theorem finiteChartFunctionFieldMap
    [Nonempty (Spec (finiteChartSourceRing f i))] :
    finiteChartRingMap f i ≫ affineChartFunctionFieldMap (finiteChartSourceInclusion f i) =
      affineChartFunctionFieldMap i ≫ dominantFunctionFieldMap f := by
  let U := finiteChartTargetOpen i
  let V := f ⁻¹ᵁ U
  letI := finiteChartTargetOpen_nonempty i
  letI := finiteChartSourceOpen_nonempty f i
  change (affineChartCoordinates i).hom ≫ f.app U ≫
      affineChartFunctionFieldMap (finiteChartSourceOpen_isAffine f i).fromSpec =
    ((affineChartCoordinates i).hom ≫ Y.germToFunctionField U) ≫ dominantFunctionFieldMap f
  rw [affineOpen_fromSpec_functionFieldMap (finiteChartSourceOpen_isAffine f i), Category.assoc,
    dominantFunctionFieldMap_germ f U]

end

end Uniruledness.AbelianCover
