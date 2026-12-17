import Uniruledness.AbelianCover.CubeChartEquations

/-!
# Smoothness of the coordinate equation charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The morphism with affine coordinate functions `r`. -/
def cubeChartCoordinateMap (r : Fin 3 → A) :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (CubeChartRing k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval r : CubeChartRing k →ₐ[k] A).toRingHom)

@[reassoc]
theorem cubeChartCoordinateMap_comp (r : Fin 3 → A) :
    cubeChartCoordinateMap k A r ≫ cubeChartStructureMap k =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [cubeChartCoordinateMap, cubeChartStructureMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (MvPolynomial.aeval r : CubeChartRing k →ₐ[k] A).commutes

/-- Taking spectra realizes the coordinate equations as the cubic pullback. -/
def cubeChartEquationPullbackIso (r : Fin 3 → A) (B : Finset (Fin 3)) :
    Spec (CommRingCat.of (CubeChartEquationAlgebra r B)) ≅
      pullback (cubeChartCoordinateMap k A r) (cubeChartMorphism k B) :=
  Scheme.Spec.mapIso (cubeChartEquationIsoPushout k r B).symm.op ≪≫
    (isPullback_SpecMap_pushout (cubeChartCoordinateRingHom k r) (cubeChartPowerRingHom k B)).isoPullback

set_option backward.isDefEq.respectTransparency false in
theorem cubeChartEquationPullbackIso_comp_fst (r : Fin 3 → A) (B : Finset (Fin 3)) :
    (cubeChartEquationPullbackIso k A r B).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap A (CubeChartEquationAlgebra r B))) := by
  let v := cubeChartCoordinateRingHom k r
  let c := cubeChartPowerRingHom k B
  let h := isPullback_SpecMap_pushout v c
  change (Spec.map (cubeChartEquationIsoPushout k r B).inv ≫ h.isoPullback.hom) ≫
    pullback.fst (Spec.map v) (Spec.map c) = _
  rw [Category.assoc, h.isoPullback_hom_fst, ← Spec.map_comp,
    cubeChartEquationIsoPushout_inv_inl]

theorem cubeChartEquationPullbackIso_comp_structureMap (r : Fin 3 → A) (B : Finset (Fin 3)) :
    (cubeChartEquationPullbackIso k A r B).hom ≫
      pullback.snd (cubeChartCoordinateMap k A r) (cubeChartMorphism k B) ≫ cubeChartStructureMap k =
        Spec.map (CommRingCat.ofHom (algebraMap k (CubeChartEquationAlgebra r B))) := by
  calc
    _ = ((cubeChartEquationPullbackIso k A r B).hom ≫ pullback.fst _ _) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
      rw [← cubeChartCoordinateMap_comp, Category.assoc, pullback.condition_assoc,
        cubeChartMorphism_comp_structureMap]
    _ = _ := by
      rw [cubeChartEquationPullbackIso_comp_fst, ← Spec.map_comp]
      rfl

/-- On an étale coordinate chart, the equations obtained by cubing the indicated
coordinates define a smooth scheme over the base. -/
theorem cubeChartEquation_smooth (r : Fin 3 → A) (B : Finset (Fin 3))
    [Etale (cubeChartCoordinateMap k A r)] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (CubeChartEquationAlgebra r B)))) := by
  rw [← cubeChartEquationPullbackIso_comp_structureMap k A r B]
  let _ := cubeChartPullback_smooth k (cubeChartCoordinateMap k A r) B
  infer_instance

end

end Uniruledness.AbelianCover
