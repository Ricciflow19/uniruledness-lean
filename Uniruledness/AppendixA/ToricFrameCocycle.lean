import Uniruledness.AppendixA.ChartFrames
import Uniruledness.AppendixA.FrameFactorizations

/-!
# The cocycle of a chart-trivialized module

The transition unit on a chart overlap restricts to the transition unit
of the same frames on any smaller face.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

private theorem faceMap_comp_toricFaceInclusion (s t : FanFace) (hst : s.val ⊆ t.val) :
    faceMap R hst ≫ toricFaceInclusion R t = toricFaceInclusion R s :=
  colimit.w (fanDiagram R) (homOfLE (show s ≤ t from hst))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictChartFrame_comp {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i : MaximalChart) (s t : FanFace) (hst : s.val ⊆ t.val) (ht : t.val ⊆ chartFacets i) :
    letI := faceMap_isOpenImmersion R ht hst
    restrictionFactorization (faceMap R hst) (toricFaceInclusion R t) (toricFaceInclusion R s)
      (faceMap_comp_toricFaceInclusion R s t hst) M ≪≫
      restrictFrame (faceMap R hst) (restrictChartFrame R frames i t ht) =
        restrictChartFrame R frames i s (hst.trans ht) := by
  let f := faceMap R hst
  let g := faceMap R ht
  let k := faceMap R (hst.trans ht)
  let a := maximalChartInclusion R i
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R ht hst
  let _ : IsOpenImmersion g := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) ht
  let _ : IsOpenImmersion k := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) (hst.trans ht)
  let e₁ : f ≫ g = k := (faceMap_comp R ht hst).symm
  let e₂ : g ≫ a = toricFaceInclusion R t := faceMap_comp_maximalChartInclusion R t i ht
  let e₃ : f ≫ toricFaceInclusion R t = toricFaceInclusion R s := faceMap_comp_toricFaceInclusion R s t hst
  let e₄ : k ≫ a = toricFaceInclusion R s := faceMap_comp_maximalChartInclusion R s i (hst.trans ht)
  change restrictionFactorization f (toricFaceInclusion R t) (toricFaceInclusion R s) e₃ M ≪≫
    restrictFrame f (restrictionFactorization g a (toricFaceInclusion R t) e₂ M ≪≫
      restrictFrame g (frames i)) =
    restrictionFactorization k a (toricFaceInclusion R s) e₄ M ≪≫ restrictFrame k (frames i)
  rw [restrictFrame_precomp, ← Iso.trans_assoc, restrictionFactorization_assoc f g a k
    (toricFaceInclusion R t) (toricFaceInclusion R s) e₁ e₂ e₃ e₄, Iso.trans_assoc,
    restrictFrame_onFactorization]

set_option backward.isDefEq.respectTransparency false in
theorem chartFrameTransition_restrict {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i j : MaximalChart) (s t : FanFace) (hst : s.val ⊆ t.val)
    (hi : t.val ⊆ chartFacets i) (hj : t.val ⊆ chartFacets j) :
    chartFrameTransition R frames i j s (hst.trans hi) (hst.trans hj) =
      Units.map (restrictChartRing R hst).toMonoidHom (chartFrameTransition R frames i j t hi hj) := by
  let f := faceMap R hst
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R hi hst
  let c := restrictionFactorization f (toricFaceInclusion R t) (toricFaceInclusion R s)
    (faceMap_comp_toricFaceInclusion R s t hst) M
  let e₁ := restrictFrame f (restrictChartFrame R frames i t hi)
  let e₂ := restrictFrame f (restrictChartFrame R frames j t hj)
  have hi' : c ≪≫ e₁ = restrictChartFrame R frames i s (hst.trans hi) :=
    restrictChartFrame_comp R frames i s t hst hi
  have hj' : c ≪≫ e₂ = restrictChartFrame R frames j s (hst.trans hj) :=
    restrictChartFrame_comp R frames j s t hst hj
  have hc : (c ≪≫ e₁).symm ≪≫ (c ≪≫ e₂) = e₁.symm ≪≫ e₂ := by
    apply Iso.ext
    simp
  unfold chartFrameTransition
  rw [← hi', ← hj']
  refine (congrArg (specStructureModuleIsoUnit (R := CommRingCat.of (ChartRing R s.val))) hc).trans ?_
  refine (congrArg (specStructureModuleIsoUnit (R := CommRingCat.of (ChartRing R s.val)))
    (restrictFrame_change f (restrictChartFrame R frames i t hi) (restrictChartFrame R frames j t hj))).trans ?_
  exact @specStructureModuleIsoUnit_restrict _ _ (CommRingCat.ofHom (restrictChartRing R hst).toRingHom)
    (faceMap_isOpenImmersion R hi hst) _

private theorem overlapFrameUnit_cocycle {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i j k : MaximalChart) {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) (hk : s ⊆ chartFacets k) :
    restrictOverlapUnit R hi hj (overlapFrameUnit R frames i j) *
      restrictOverlapUnit R hj hk (overlapFrameUnit R frames j k) =
        restrictOverlapUnit R hi hk (overlapFrameUnit R frames i k) := by
  let t : FanFace := ⟨s, i, hi⟩
  change Units.map _ (chartFrameTransition R frames i j (overlapFace i j) _ _) *
    Units.map _ (chartFrameTransition R frames j k (overlapFace j k) _ _) =
      Units.map _ (chartFrameTransition R frames i k (overlapFace i k) _ _)
  rw [← chartFrameTransition_restrict R frames i j t (overlapFace i j) (Finset.subset_inter hi hj)
    Finset.inter_subset_left Finset.inter_subset_right,
    ← chartFrameTransition_restrict R frames j k t (overlapFace j k) (Finset.subset_inter hj hk)
    Finset.inter_subset_left Finset.inter_subset_right,
    ← chartFrameTransition_restrict R frames i k t (overlapFace i k) (Finset.subset_inter hi hk)
    Finset.inter_subset_left Finset.inter_subset_right]
  exact chartFrameTransition_mul R frames i j k t hi hj hk

/-- Extract the transition cocycle using the convention that `unit i j` sends coordinates from
chart `j` to chart `i`. -/
noncomputable def maximalChartFramesCocycle {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) : ToricUnitCocycle R where
  unit i j := (overlapFrameUnit R frames i j)⁻¹
  cocycle i j k _ hi hj hk := by
    rw [map_inv, map_inv, map_inv]
    exact (mul_inv_rev _ _).symm.trans <|
      congrArg Inv.inv ((mul_comm _ _).trans (overlapFrameUnit_cocycle R frames i j k hi hj hk))

theorem maximalChartFramesCocycle_unit_eq_changeFrame {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i j : MaximalChart) :
    (maximalChartFramesCocycle R frames).unit i j =
      specStructureModuleIsoUnit
        ((restrictChartFrame R frames j (overlapFace i j) Finset.inter_subset_right).symm ≪≫
          restrictChartFrame R frames i (overlapFace i j) Finset.inter_subset_left) := by
  apply Units.ext
  rfl

end Uniruledness.AppendixA
