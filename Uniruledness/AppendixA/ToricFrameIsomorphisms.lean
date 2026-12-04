import Uniruledness.AppendixA.ToricFrameClasses

/-!
# Isomorphism invariance of the Cartier coordinates

A module isomorphism transports its chart frames. These frames have the
same transition units, so the Cartier coordinates are invariant under
module isomorphism.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionFactorization_naturality {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    [IsOpenImmersion k] (h : f ≫ g = k) {M N : Z.Modules} (e : M ≅ N) :
    (Scheme.Modules.restrictFunctor k).mapIso e ≪≫ restrictionFactorization f g k h N =
      restrictionFactorization f g k h M ≪≫
        (Scheme.Modules.restrictFunctor f).mapIso ((Scheme.Modules.restrictFunctor g).mapIso e) := by
  let η := (Scheme.Modules.restrictFunctorCongr h.symm) ≪≫ (Scheme.Modules.restrictFunctorComp f g)
  apply Iso.ext
  exact η.hom.naturality e.hom

variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

/-- Transport the chart frames across an isomorphism of global modules. -/
noncomputable def maximalChartFramesPullback {M N : (toricScheme R).Modules}
    (e : M ≅ N) (b : MaximalChartFrames R N) : MaximalChartFrames R M :=
  fun i => (Scheme.Modules.restrictFunctor (maximalChartInclusion R i)).mapIso e ≪≫ b i

set_option backward.isDefEq.respectTransparency false in
private theorem restrictChartFrame_pullback {M N : (toricScheme R).Modules} (e : M ≅ N)
    (b : MaximalChartFrames R N) (i : MaximalChart) (s : FanFace) (h : s.val ⊆ chartFacets i) :
    restrictChartFrame R (maximalChartFramesPullback R e b) i s h =
      (Scheme.Modules.restrictFunctor (toricFaceInclusion R s)).mapIso e ≪≫ restrictChartFrame R b i s h := by
  let f := faceMap R h
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) h
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let he : f ≫ g = k := faceMap_comp_maximalChartInclusion R s i h
  change restrictionFactorization f g k he M ≪≫
    restrictFrame f ((Scheme.Modules.restrictFunctor g).mapIso e ≪≫ b i) =
      (Scheme.Modules.restrictFunctor k).mapIso e ≪≫ restrictionFactorization f g k he N ≪≫ restrictFrame f (b i)
  rw [restrictFrame_precomp, ← Iso.trans_assoc, ← restrictionFactorization_naturality f g k he e,
    Iso.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem overlapFrameUnit_pullback {M N : (toricScheme R).Modules} (e : M ≅ N)
    (b : MaximalChartFrames R N) (i j : MaximalChart) :
    overlapFrameUnit R (maximalChartFramesPullback R e b) i j = overlapFrameUnit R b i j := by
  let s := overlapFace i j
  let c := (Scheme.Modules.restrictFunctor (toricFaceInclusion R s)).mapIso e
  let e₁ := restrictChartFrame R b i s Finset.inter_subset_left
  let e₂ := restrictChartFrame R b j s Finset.inter_subset_right
  unfold overlapFrameUnit chartFrameTransition
  rw [restrictChartFrame_pullback, restrictChartFrame_pullback]
  have h : (c ≪≫ e₁).symm ≪≫ (c ≪≫ e₂) = e₁.symm ≪≫ e₂ := by
    apply Iso.ext
    simp
  exact congrArg (specStructureModuleIsoUnit (R := CommRingCat.of (ChartRing R s.val))) h

/-- Isomorphic chart-trivialized modules have equal Cartier coordinates. -/
theorem maximalChartFramesCocycle_coordinates_of_iso [IsDomain R] {M N : (toricScheme R).Modules}
    (e : M ≅ N) (a : MaximalChartFrames R M) (b : MaximalChartFrames R N) :
    (maximalChartFramesCocycle R a).coordinates = (maximalChartFramesCocycle R b).coordinates := by
  rw [maximalChartFramesCocycle_coordinates_eq R a (maximalChartFramesPullback R e b)]
  apply (ToricUnitCocycle.exponents_eq_iff_coordinates _ _).mp
  intro i j
  exact congrArg (fun u => chartUnitExponent R u⁻¹) (overlapFrameUnit_pullback R e b i j)

end Uniruledness.AppendixA
