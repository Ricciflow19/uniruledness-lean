import Uniruledness.AppendixA.WallGeometricOverlap
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Comparison of the geometric wall curves

The affine-line charts and their reciprocal-coordinate gluing identify
any two of the reduced wall curves.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The two affine-line charts cover the reduced wall curve. -/
noncomputable def wallAffineCover (w : WallIndex) : (wallCurve R w).OpenCover where
  I₀ := Fin 2
  X _ := Spec (CommRingCat.of (Polynomial R))
  f := wallAffineChart R w
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨wallAffineCharts_jointlySurjective R w, wallAffineChart_isOpenImmersion R w⟩

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallAffineCover_gluing (w v : WallIndex) (i j : Fin 2) :
    pullback.fst (wallAffineChart R w i) (wallAffineChart R w j) ≫ wallAffineChart R v i =
      pullback.snd (wallAffineChart R w i) (wallAffineChart R w j) ≫ wallAffineChart R v j := by
  letI (i : Fin 2) : IsOpenImmersion (wallAffineChart R w i) := wallAffineChart_isOpenImmersion R w i
  have hdiag (e : Fin 2) :
      pullback.fst (wallAffineChart R w e) (wallAffineChart R w e) ≫ wallAffineChart R v e =
        pullback.snd (wallAffineChart R w e) (wallAffineChart R w e) ≫ wallAffineChart R v e :=
    congrArg (fun p => p ≫ wallAffineChart R v e) ((cancel_mono (wallAffineChart R w e)).mp pullback.condition)
  have h01 :
      pullback.fst (wallAffineChart R w 0) (wallAffineChart R w 1) ≫ wallAffineChart R v 0 =
        pullback.snd (wallAffineChart R w 0) (wallAffineChart R w 1) ≫ wallAffineChart R v 1 := by
    apply (cancel_epi (wallLaurentPullbackIso R w).hom).mp
    rw [← Category.assoc, ← Category.assoc, wallLaurentPullbackIso_hom_fst, wallLaurentPullbackIso_hom_snd]
    exact wallLaurent_comp_eq R v
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact h01
  · let f := wallAffineChart R w 0
    let g := wallAffineChart R w 1
    let p := wallAffineChart R v 0
    let q := wallAffineChart R v 1
    let e := pullbackSymmetry g f
    have hfst : e.hom ≫ pullback.fst f g = pullback.snd g f := pullbackSymmetry_hom_comp_fst _ _
    have hsnd : e.hom ≫ pullback.snd f g = pullback.fst g f := pullbackSymmetry_hom_comp_snd _ _
    change pullback.fst g f ≫ q = pullback.snd g f ≫ p
    calc
      _ = (e.hom ≫ pullback.snd f g) ≫ q := congrArg (· ≫ q) hsnd.symm
      _ = e.hom ≫ (pullback.snd f g ≫ q) := Category.assoc _ _ _
      _ = e.hom ≫ (pullback.fst f g ≫ p) := congrArg (e.hom ≫ ·) h01.symm
      _ = (e.hom ≫ pullback.fst f g) ≫ p := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ p) hfst
  · exact hdiag 1

private noncomputable def wallCurveComparison (w v : WallIndex) : wallCurve R w ⟶ wallCurve R v :=
  (wallAffineCover R w).glueMorphisms (wallAffineChart R v) (wallAffineCover_gluing R w v)

@[reassoc, simp]
private theorem wallAffineChart_comp_comparison (w v : WallIndex) (i : Fin 2) :
    wallAffineChart R w i ≫ wallCurveComparison R w v = wallAffineChart R v i :=
  (wallAffineCover R w).ι_glueMorphisms _ _ i

set_option backward.isDefEq.respectTransparency false in
/-- Any two reduced wall curves are isomorphic, compatibly with both charts. -/
noncomputable def wallCurveIso (w v : WallIndex) : wallCurve R w ≅ wallCurve R v where
  hom := wallCurveComparison R w v
  inv := wallCurveComparison R v w
  hom_inv_id := by
    apply (wallAffineCover R w).hom_ext
    intro i
    change wallAffineChart R w i ≫ (wallCurveComparison R w v ≫ wallCurveComparison R v w) =
      wallAffineChart R w i ≫ 𝟙 _
    rw [wallAffineChart_comp_comparison_assoc, wallAffineChart_comp_comparison, Category.comp_id]
  inv_hom_id := by
    apply (wallAffineCover R v).hom_ext
    intro i
    change wallAffineChart R v i ≫ (wallCurveComparison R v w ≫ wallCurveComparison R w v) =
      wallAffineChart R v i ≫ 𝟙 _
    rw [wallAffineChart_comp_comparison_assoc, wallAffineChart_comp_comparison, Category.comp_id]

@[reassoc, simp]
theorem wallAffineChart_comp_wallCurveIso (w v : WallIndex) (i : Fin 2) :
    wallAffineChart R w i ≫ (wallCurveIso R w v).hom = wallAffineChart R v i :=
  wallAffineChart_comp_comparison R w v i

set_option backward.isDefEq.respectTransparency false in
theorem wallAffineChart_comp_structureMap (w : WallIndex) (i : Fin 2) :
    wallAffineChart R w i ≫ wallCurveInclusion R w ≫ toricStructureMap R =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  rw [← Category.assoc, wallAffineChart_comp, Category.assoc, maximalChartInclusion_comp_structureMap]
  let a : CommRingCat.of R ⟶ CommRingCat.of (ChartRing R (chartFacets (wallChart w i))) :=
    CommRingCat.ofHom (algebraMap R _)
  let b : CommRingCat.of (ChartRing R (chartFacets (wallChart w i))) ⟶ CommRingCat.of (Polynomial R) :=
    CommRingCat.ofHom (wallChartEvaluation R w i).toRingHom
  have hab : a ≫ b = CommRingCat.ofHom (algebraMap R (Polynomial R)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (wallChartEvaluation R w i).commutes r
  exact (Spec.map_comp a b).symm.trans (congrArg Spec.map hab)

set_option backward.isDefEq.respectTransparency false in
theorem wallCurveIso_comp_structureMap (w v : WallIndex) :
    (wallCurveIso R w v).hom ≫ wallCurveInclusion R v ≫ toricStructureMap R =
      wallCurveInclusion R w ≫ toricStructureMap R := by
  apply (wallAffineCover R w).hom_ext
  intro i
  change wallAffineChart R w i ≫ (wallCurveIso R w v).hom ≫ wallCurveInclusion R v ≫ toricStructureMap R =
    wallAffineChart R w i ≫ wallCurveInclusion R w ≫ toricStructureMap R
  rw [wallAffineChart_comp_wallCurveIso_assoc, wallAffineChart_comp_structureMap,
    wallAffineChart_comp_structureMap]

end Uniruledness.AppendixA
