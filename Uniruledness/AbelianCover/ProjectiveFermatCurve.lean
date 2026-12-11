import Uniruledness.AbelianCover.AffineFermatCurve
import Uniruledness.AppendixA.ProjectiveHypersurface

/-!
# The smooth projective Fermat plane cubic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable (K : Type) [Field K] [CharZero K]

/-- The homogeneous Fermat equation in three coordinates. -/
def fermatPlaneEquation : MvPolynomial (Fin 3) K := ∑ i, MvPolynomial.X i ^ 3

private theorem fermatPlaneEquation_homogeneous : (fermatPlaneEquation K).IsHomogeneous 3 := by
  change fermatPlaneEquation K ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 3
  refine Submodule.sum_mem _ fun i _ => ?_
  simpa only [map_one, one_mul] using MvPolynomial.isHomogeneous_C_mul_X_pow (1 : K) i 3

/-- The Fermat plane cubic as a projective scheme. -/
abbrev fermatPlaneCurve := projectiveHypersurface (fermatPlaneEquation_homogeneous K)

/-- Its map to the coefficient field. -/
abbrev fermatPlaneCurveMap := projectiveHypersurfaceStructureMap (fermatPlaneEquation_homogeneous K)

theorem fermatPlaneCurveMap_isProper : IsProper (fermatPlaneCurveMap K) :=
  projectiveHypersurfaceStructureMap_isProper _

private abbrev J (i : Fin 3) := {j : Fin 3 // j ≠ i}

private theorem fermatPlaneCoordinate_card (i : Fin 3) : Fintype.card (J i) = 2 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun j : Fin 3 => j ≠ i) = Finset.univ.erase i := by ext j; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

set_option backward.isDefEq.respectTransparency false in
private theorem fermatPlaneEquation_dehomogenize (i : Fin 3) :
    MvPolynomial.aeval (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K) =
      affineFermatEquation K (J i) := by
  let t (j : Fin 3) := projectiveCoordinateAffineValue K i j ^ 3
  have hCoord : ∀ j : J i, t j = (MvPolynomial.X j : MvPolynomial (J i) K) ^ 3 := by
    intro j
    simp only [t, projectiveCoordinateAffineValue, dif_neg j.property]
  have hi : t i = 1 := by simp [t, projectiveCoordinateAffineValue]
  simp only [fermatPlaneEquation, map_sum, map_pow, MvPolynomial.aeval_X, affineFermatEquation]
  change (∑ j, t j) = 1 + _
  rw [← Finset.sum_erase_add Finset.univ t (Finset.mem_univ i), hi, add_comm]
  rw [Finset.sum_subtype (p := fun j => j ≠ i) _ (fun j => by simp) t]
  exact congrArg (1 + ·) (Finset.sum_congr rfl (fun j _ => hCoord j))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Fermat cubic is smooth of relative dimension one over the ground field. -/
theorem fermatPlaneCurveMap_smoothOfRelativeDimension : SmoothOfRelativeDimension 1 (fermatPlaneCurveMap K) := by
  let h := fermatPlaneEquation_homogeneous K
  let C := projectiveHypersurfaceOpenCover h
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) C).mpr
  intro i
  change Fin 3 at i
  change SmoothOfRelativeDimension 1 (projectiveHypersurfaceChart h i ≫ fermatPlaneCurveMap K)
  rw [projectiveHypersurfaceChart_comp_structureMap]
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K
    (MvPolynomial (J i) K ⧸ Ideal.span {MvPolynomial.aeval
      (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K)}))))
  rw [fermatPlaneEquation_dehomogenize]
  exact affineFermatRing_smoothOfRelativeDimension K (J i) (fermatPlaneCoordinate_card i)

private def fermatPlaneAffinePoint (i : Fin 3) (j : J i) :
    hypersurfaceAffineRing (F := fermatPlaneEquation K) i →ₐ[K] K := by
  change (MvPolynomial (J i) K ⧸ Ideal.span {MvPolynomial.aeval
    (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K)}) →ₐ[K] K
  rw [fermatPlaneEquation_dehomogenize]
  exact affineFermatPoint K (J i) j

/-- An explicit ground-field point on the smooth projective cubic. -/
def fermatPlaneCurvePoint : Spec (CommRingCat.of K) ⟶ fermatPlaneCurve K :=
  Spec.map (CommRingCat.ofHom (fermatPlaneAffinePoint K 0 ⟨1, by decide⟩).toRingHom) ≫
    projectiveHypersurfaceChart (fermatPlaneEquation_homogeneous K) 0

theorem fermatPlaneCurvePoint_comp_structureMap :
    fermatPlaneCurvePoint K ≫ fermatPlaneCurveMap K = 𝟙 _ := by
  let e := fermatPlaneAffinePoint K 0 ⟨1, by decide⟩
  unfold fermatPlaneCurvePoint
  rw [Category.assoc, projectiveHypersurfaceChart_comp_structureMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have h : e.toRingHom.comp (algebraMap K _) = RingHom.id K := RingHom.ext e.commutes
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

end

end Uniruledness.AbelianCover
