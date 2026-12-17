import Uniruledness.AbelianCover.CotangentCechPreimageComparison
import Uniruledness.AbelianCover.SchemeAffineSectionEvaluationFunctoriality
import Uniruledness.AbelianCover.SchemeCotangentPresheafPullback
import Uniruledness.AbelianCover.ToricWallCechAlgebraMaps
import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# Restrict sections on the preimage cover to a lifted wall curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {Z : Scheme.{u}}
variable (p : Z ⟶ toricScheme K) (w : WallIndex) (c : wallCurve K w ⟶ Z)
variable (hc : c ≫ p = wallCurveInclusion K w)

private abbrev coverOpens (i : MaximalChart) := p ⁻¹ᵁ toricCechChartOpen K i
private abbrev wallPair := ({wallChart w 0, wallChart w 1} : Finset MaximalChart)
private abbrev wAffine (e : Fin 2) := wallAffineChart K w e ≫ c
private abbrev wLaurent := wallLaurentCurveMap K w ≫ c

include hc in
private theorem wallAffineProjection (e : Fin 2) :
    wAffine K w c e ≫ p = wallChartMap K w e ≫ maximalChartInclusion K (wallChart w e) := by
  rw [Category.assoc, hc, wallAffineChart_comp]

include hc in
private theorem wallAffineInside (e : Fin 2) :
    ⊤ ≤ (wAffine K w c e) ⁻¹ᵁ coverOpens K p (wallChart w e) := by
  intro x _
  have h := congrArg (fun a : Spec (CommRingCat.of (Polynomial K)) ⟶ toricScheme K => a x)
    (wallAffineProjection K p w c hc e)
  change p ((wAffine K w c e) x) = maximalChartInclusion K _ (wallChartMap K w e x) at h
  change p ((wAffine K w c e) x) ∈ toricCechChartOpen K (wallChart w e)
  rw [h]
  exact ⟨wallChartMap K w e x, rfl⟩

private theorem wallLaurentProjection_comp_lift (e : Fin 2) :
    Spec.map (CommRingCat.ofHom (wallLaurentAffineEvaluation K e).toRingHom) ≫ wAffine K w c e =
      wLaurent K w c := by
  rw [show CommRingCat.ofHom (wallLaurentAffineEvaluation K e).toRingHom = wallLaurentProjectionRingHom K e
    from by fin_cases e <;> rfl, ← wallLaurentProjection_eq_specMap,
    ← Category.assoc, wallLaurentProjection_comp_affineChart]

include hc in
private theorem wallLaurentInside :
    ⊤ ≤ (wLaurent K w c) ⁻¹ᵁ ((wallPair w).inf (coverOpens K p)) := by
  rw [schemePreimage_cechInf]
  apply Finset.le_inf
  intro i hi
  obtain h | h := Finset.mem_insert.mp hi
  · subst i
    rw [← wallLaurentProjection_comp_lift K w c 0, Scheme.Hom.comp_preimage]
    simpa using (Spec.map (CommRingCat.ofHom (wallLaurentAffineEvaluation K 0).toRingHom)).preimage_mono
      (wallAffineInside K p w c hc 0)
  · obtain rfl := Finset.mem_singleton.mp h
    rw [← wallLaurentProjection_comp_lift K w c 1, Scheme.Hom.comp_preimage]
    simpa using (Spec.map (CommRingCat.ofHom (wallLaurentAffineEvaluation K 1).toRingHom)).preimage_mono
      (wallAffineInside K p w c hc 1)

include hc in
private theorem wallAffineOverGround (e : Fin 2) :
    wAffine K w c e ≫ (p ≫ toricStructureMap K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  rw [← Category.assoc, wallAffineProjection K p w c hc, Category.assoc,
    maximalChartInclusion_comp_structureMap]
  exact specMap_comp_affineGround K (wallChartEvaluation K w e)

include hc in
private theorem wallLaurentOverGround :
    wLaurent K w c ≫ (p ≫ toricStructureMap K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
  rw [← wallLaurentProjection_comp_lift K w c 0, Category.assoc, wallAffineOverGround K p w c hc]
  exact specMap_comp_affineGround K (wallLaurentAffineEvaluation K 0)

/-- Evaluate the actual sections of a preimage chart on the affine wall. -/
def liftedWallAffineSectionEvaluation (e : Fin 2) :
    (schemeSectionsOver K (p ≫ toricStructureMap K)).obj
      (op (({wallChart w e} : Finset MaximalChart).inf (coverOpens K p))) →ₐ[K] Polynomial K :=
  schemeAffineSectionEvaluation K (p ≫ toricStructureMap K) (wAffine K w c e) _
    (by simpa only [Finset.inf_singleton] using wallAffineInside K p w c hc e)
    (wallAffineOverGround K p w c hc e)

/-- Evaluate the actual sections of the preimage intersection on the
Laurent overlap of both lifted affine wall charts. -/
def liftedWallLaurentSectionEvaluation :
    (schemeSectionsOver K (p ≫ toricStructureMap K)).obj (op ((wallPair w).inf (coverOpens K p))) →ₐ[K]
      LaurentPolynomial K :=
  schemeAffineSectionEvaluation K (p ≫ toricStructureMap K) (wLaurent K w c) _
    (wallLaurentInside K p w c hc) (wallLaurentOverGround K p w c hc)

/-- Pull back the section algebra of the two base charts' overlap
to the actual overlap of their preimages. -/
def liftedWallBaseSectionPullback :
    (schemeSectionsOver K (toricStructureMap K)).obj (op ((wallPair w).inf (toricCechChartOpen K))) →ₐ[K]
      (schemeSectionsOver K (p ≫ toricStructureMap K)).obj (op ((wallPair w).inf (coverOpens K p))) :=
  let e := eqToHom (congrArg op (schemePreimage_cechInf p (toricCechChartOpen K) (wallPair w)))
  ((schemeSectionsOver K (p ≫ toricStructureMap K)).map e).hom.comp
    ((schemeSectionsOverPullback K (toricStructureMap K) p).app
      (op ((wallPair w).inf (toricCechChartOpen K)))).hom

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- All lifts evaluate a section pulled back from the base identically
on their Laurent overlaps. -/
theorem liftedWallLaurentSectionEvaluation_baseIndependent
    (c' : wallCurve K w ⟶ Z) (hc' : c' ≫ p = wallCurveInclusion K w) :
    (liftedWallLaurentSectionEvaluation K p w c hc).comp (liftedWallBaseSectionPullback K p w) =
      (liftedWallLaurentSectionEvaluation K p w c' hc').comp (liftedWallBaseSectionPullback K p w) := by
  let U := (wallPair w).inf (toricCechChartOpen K)
  let V := (wallPair w).inf (coverOpens K p)
  let hV : p ⁻¹ᵁ U = V := schemePreimage_cechInf p (toricCechChartOpen K) (wallPair w)
  let C := wLaurent K w c
  let C' := wLaurent K w c'
  let f := toricStructureMap K
  have hC : ⊤ ≤ (C ≫ p) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hV]
    exact wallLaurentInside K p w c hc
  have hC' : ⊤ ≤ (C' ≫ p) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hV]
    exact wallLaurentInside K p w c' hc'
  have he : C ≫ p = C' ≫ p := by
    change (wallLaurentCurveMap K w ≫ c) ≫ p = (wallLaurentCurveMap K w ≫ c') ≫ p
    simp only [Category.assoc, hc, hc']
  apply AlgHom.ext
  intro x
  let e := eqToHom (congrArg op hV)
  change schemeAffineSectionEvaluation K (p ≫ f) C V (wallLaurentInside K p w c hc)
      (wallLaurentOverGround K p w c hc) (Z.presheaf.map e (p.appLE U (p ⁻¹ᵁ U) le_rfl x)) =
    schemeAffineSectionEvaluation K (p ≫ f) C' V (wallLaurentInside K p w c' hc')
      (wallLaurentOverGround K p w c' hc') (Z.presheaf.map e (p.appLE U (p ⁻¹ᵁ U) le_rfl x))
  simp only [Scheme.Hom.appLE_eq_app]
  let E := (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).hom
  calc
    _ = E ((C ≫ p).appLE U ⊤ hC x) :=
      schemeAffineSectionEvaluation_app_of_eq_open K f p C hV (wallLaurentInside K p w c hc)
        hC (wallLaurentOverGround K p w c hc) x
    _ = E ((C' ≫ p).appLE U ⊤ hC' x) :=
      congrArg (fun a => E (a x)) (affineAppLE_congr he U hC hC')
    _ = _ :=
      (schemeAffineSectionEvaluation_app_of_eq_open K f p C' hV (wallLaurentInside K p w c' hc')
        hC' (wallLaurentOverGround K p w c' hc') x).symm

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem liftedWallSectionEvaluation_restrict (e : Fin 2) :
    let h : (wallPair w).inf (coverOpens K p) ≤ ({wallChart w e} : Finset MaximalChart).inf (coverOpens K p) :=
      Finset.le_inf fun i hi => Finset.inf_le (Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w e) hi)
    (liftedWallLaurentSectionEvaluation K p w c hc).comp
      ((schemeSectionsOver K (p ≫ toricStructureMap K)).map (homOfLE h).op).hom =
      (wallLaurentAffineEvaluation K e).comp (liftedWallAffineSectionEvaluation K p w c hc e) := by
  intro h
  exact schemeAffineSectionEvaluation_comp_restrict K (p ≫ toricStructureMap K)
    (wAffine K w c e) (wLaurent K w c) (wallLaurentAffineEvaluation K e)
    (wallLaurentProjection_comp_lift K w c e) h _ _ _ _

end

end Uniruledness.AbelianCover
