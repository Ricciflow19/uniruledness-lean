import Uniruledness.AbelianCover.MixedBranchChart

/-!
# Smoothness of the mixed local cover at any number of branches
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The affine map to the chart defined by the vanishing branches. -/
def mixedChartCoreMorphism (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) :
    Spec (CommRingCat.of (CubicRootAlgebra a)) ⟶ Spec (CommRingCat.of (CubeChartEquationAlgebra r B)) :=
  Spec.map (CommRingCat.ofHom (mixedChartCoreMap a r B hr).toRingHom)

theorem mixedChartCoreMorphism_etale (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i)) (h3 : IsUnit (3 : A)) :
    Etale (mixedChartCoreMorphism A a r B hr) := by
  let Q := CubeChartEquationAlgebra r B
  let P := CubicRootAlgebra a
  let _ : Algebra Q P := (mixedChartCoreMap a r B hr).toRingHom.toAlgebra
  let _ : Algebra.Etale Q P := mixedChart_etale a r B hr hUnit h3
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale Q P)

/-- Using the coordinates after cubing, the mixed local cover maps to affine three-space. -/
def mixedChartToAffineSpace (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) :
    Spec (CommRingCat.of (CubicRootAlgebra a)) ⟶ Spec (CommRingCat.of (CubeChartRing k)) :=
  mixedChartCoreMorphism A a r B hr ≫ (cubeChartEquationPullbackIso k A r B).hom ≫
    pullback.snd (cubeChartCoordinateMap k A r) (cubeChartMorphism k B)

/-- The mixed chart is étale over affine three-space whenever the given coordinates are
étale coordinates and the sections away from the branches are units. -/
theorem mixedChartToAffineSpace_etale (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] :
    Etale (mixedChartToAffineSpace k A a r B hr) := by
  let _ := mixedChartCoreMorphism_etale A a r B hr hUnit h3
  unfold mixedChartToAffineSpace
  infer_instance

theorem mixedChart_smoothOfRelativeDimension (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] :
    SmoothOfRelativeDimension 3 (Spec.map (CommRingCat.ofHom (algebraMap k (CubicRootAlgebra a)))) := by
  let Q := CubeChartEquationAlgebra r B
  let f := mixedChartToAffineSpace k A a r B hr
  have h : f ≫ cubeChartStructureMap k = Spec.map (CommRingCat.ofHom (algebraMap k (CubicRootAlgebra a))) := by
    simp only [f, mixedChartToAffineSpace, Category.assoc, cubeChartEquationPullbackIso_comp_structureMap]
    unfold mixedChartCoreMorphism
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext ((mixedChartCoreMap a r B hr).restrictScalars k).commutes
  rw [← h]
  letI : Etale f := mixedChartToAffineSpace_etale k A a r B hr hUnit h3
  letI := cubeChartStructureMap_smoothOfRelativeDimension k
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 3) (f ≫ cubeChartStructureMap k))

theorem mixedChart_smooth (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (CubicRootAlgebra a)))) := by
  letI := mixedChart_smoothOfRelativeDimension k A a r B hr hUnit h3
  exact SmoothOfRelativeDimension.smooth 3 _

end

end Uniruledness.AbelianCover
