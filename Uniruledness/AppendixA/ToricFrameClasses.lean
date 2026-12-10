import Uniruledness.AppendixA.CartierClasses
import Uniruledness.AppendixA.ToricFrameCocycle

/-!
# Independence of the chosen maximal-chart frames

Changing a chart frame rescales it by a unit of the maximal-chart ring.
These units have zero character exponents, so the Cartier coordinates of
the extracted cocycle depend only on the chart-trivialized module.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u
variable (R : Type u) [CommRing R]

private theorem specFrameChange_comp {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (e₁ e₂ e₃ : M ≅ structureModule (Spec A)) :
    specStructureModuleIsoUnit (e₁.symm ≪≫ e₂) * specStructureModuleIsoUnit (e₂.symm ≪≫ e₃) =
      specStructureModuleIsoUnit (e₁.symm ≪≫ e₃) := by
  simp only [specStructureModuleIsoUnit, ← map_mul]
  exact congrArg (Units.map (Scheme.ΓSpecIso A).hom.hom.toMonoidHom)
    (structureModuleIsoUnit_changeFrame e₁ e₂ e₃)

set_option backward.isDefEq.respectTransparency false in
private theorem chartRescaling_restrict {M : (toricScheme R).Modules}
    (a b : MaximalChartFrames R M) (i : MaximalChart) (s : FanFace) (h : s.val ⊆ chartFacets i) :
    specStructureModuleIsoUnit ((restrictChartFrame R a i s h).symm ≪≫ restrictChartFrame R b i s h) =
      Units.map (restrictChartRing R h).toRingHom.toMonoidHom (specStructureModuleIsoUnit ((a i).symm ≪≫ b i)) := by
  let f := faceMap R h
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) h
  let _ : IsOpenImmersion (maximalChartInclusion R i) := maximalChartInclusion_isOpenImmersion R i
  let _ : IsOpenImmersion (toricFaceInclusion R s) := toricFaceInclusion_isOpenImmersion R s
  let c := restrictionFactorization f (maximalChartInclusion R i) (toricFaceInclusion R s)
    (faceMap_comp_maximalChartInclusion R s i h) M
  have hc : (c ≪≫ restrictFrame f (a i)).symm ≪≫ (c ≪≫ restrictFrame f (b i)) =
      (restrictFrame f (a i)).symm ≪≫ restrictFrame f (b i) := by
    apply Iso.ext
    simp
  change specStructureModuleIsoUnit ((c ≪≫ restrictFrame f (a i)).symm ≪≫ (c ≪≫ restrictFrame f (b i))) = _
  refine (congrArg (specStructureModuleIsoUnit (R := CommRingCat.of (ChartRing R s.val))) hc).trans ?_
  refine (congrArg (specStructureModuleIsoUnit (R := CommRingCat.of (ChartRing R s.val)))
    (restrictFrame_change f (a i) (b i))).trans ?_
  exact @specStructureModuleIsoUnit_restrict _ _ (CommRingCat.ofHom (restrictChartRing R h).toRingHom)
    (faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) h) _

private theorem chartRescaling_exponent_zero [IsDomain R] {M : (toricScheme R).Modules}
    (a b : MaximalChartFrames R M) (i : MaximalChart) (s : FanFace) (h : s.val ⊆ chartFacets i) :
    chartUnitExponent R
      (specStructureModuleIsoUnit ((restrictChartFrame R a i s h).symm ≪≫ restrictChartFrame R b i s h)) = 0 := by
  let v : (ChartRing R (chartFacets i))ˣ := specStructureModuleIsoUnit ((a i).symm ≪≫ b i)
  calc
    _ = chartUnitExponent R (Units.map (restrictChartRing R h).toMonoidHom v) :=
      congrArg (chartUnitExponent R) (chartRescaling_restrict R a b i s h)
    _ = chartUnitExponent R v := chartUnitExponent_restrict R h v
    _ = 0 := maximalChartUnit_exponent_eq_zero R i v

/-- The Cartier coordinates of a chart-trivialized module are independent of its chosen frames. -/
theorem maximalChartFramesCocycle_coordinates_eq [IsDomain R] {M : (toricScheme R).Modules}
    (a b : MaximalChartFrames R M) :
    (maximalChartFramesCocycle R a).coordinates = (maximalChartFramesCocycle R b).coordinates := by
  apply (ToricUnitCocycle.exponents_eq_iff_coordinates _ _).mp
  intro i j
  let s := overlapFace i j
  let aᵢ := restrictChartFrame R a i s Finset.inter_subset_left
  let aⱼ := restrictChartFrame R a j s Finset.inter_subset_right
  let bᵢ := restrictChartFrame R b i s Finset.inter_subset_left
  let bⱼ := restrictChartFrame R b j s Finset.inter_subset_right
  have h := (specFrameChange_comp aᵢ aⱼ bⱼ).trans (specFrameChange_comp aᵢ bᵢ bⱼ).symm
  have he := congrArg (chartUnitExponent R) h
  simp only [chartUnitExponent_mul] at he
  have hi := chartRescaling_exponent_zero R a b i s Finset.inter_subset_left
  have hj := chartRescaling_exponent_zero R a b j s Finset.inter_subset_right
  change chartUnitExponent R (specStructureModuleIsoUnit (aᵢ.symm ≪≫ aⱼ))⁻¹ =
    chartUnitExponent R (specStructureModuleIsoUnit (bᵢ.symm ≪≫ bⱼ))⁻¹
  simp only [chartUnitExponent_inv, neg_inj]
  calc
    _ = _ + 0 := (add_zero _).symm
    _ = _ := congrArg (_ + ·) hj.symm
    _ = _ := he
    _ = 0 + _ := congrArg (· + _) hi
    _ = _ := zero_add _

end Uniruledness.AppendixA
