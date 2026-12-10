import Uniruledness.AbelianCover.CotangentCechPreimagePullback
import Uniruledness.AbelianCover.CotangentCechCoverRefinement
import Uniruledness.AbelianCover.LiftedWallCotangentCechTrace
import Uniruledness.AbelianCover.LiftedWallCoverRefinement
import Uniruledness.AbelianCover.SchemeAffineSectionEvaluationFunctoriality

/-!
# Restricting lifted wall traces to the two standard affine charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] (w : WallIndex)

private abbrev pair := ({0, 1} : Finset (Fin 2))
private abbrev T := ({wallChart w 0, wallChart w 1} : Finset MaximalChart)
private abbrev W := pair.inf (wallAffineCechOpen K w)

/-- The Laurent coordinate evaluation for a wall ground map equal
to its structure map. -/
def wallLaurentEvaluationOfGround (g : wallCurve K w ⟶ Spec (CommRingCat.of K))
    (hg : g = wallStructureMap K w) :
    (schemeSectionsOver K g).obj (op (W K w)) →ₐ[K] LaurentPolynomial K := by
  subst g
  exact wallLaurentCechEvaluation K w

/-- The trace on ordinary cotangent Čech cohomology of the standard
wall charts with the indicated ground map. -/
def wallAffineCotangentCechTraceOfGround (g : wallCurve K w ⟶ Spec (CommRingCat.of K))
    (hg : g = wallStructureMap K w) :
    ModulePresheafCechHOne (schemeCotangentPresheaf K g) (wallAffineCechOpen K w) →ₗ[K] K := by
  subst g
  exact wallAffineCotangentCechTrace K w

private theorem wallAffineCotangentCechTraceOfGround_mk (g : wallCurve K w ⟶ Spec (CommRingCat.of K))
    (hg : g = wallStructureMap K w)
    (z : (modulePresheafCechDifferentialOne (schemeCotangentPresheaf K g) (wallAffineCechOpen K w)).ker) :
    wallAffineCotangentCechTraceOfGround K w g hg (Submodule.Quotient.mk z) =
      wallLaurentCotangentTrace K (cotangentOfAlgHom (wallLaurentEvaluationOfGround K w g hg) (z.val 0 1)) := by
  subst g
  rfl

private theorem wallLaurentEvaluationOfGround_affine (g : wallCurve K w ⟶ Spec (CommRingCat.of K))
    (hg : g = wallStructureMap K w)
    (h : ⊤ ≤ (wallLaurentCurveMap K w) ⁻¹ᵁ W K w)
    (hG : wallLaurentCurveMap K w ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)))) :
    wallLaurentEvaluationOfGround K w g hg =
      schemeAffineSectionEvaluation K g (wallLaurentCurveMap K w) (W K w) h hG := by
  subst g
  rfl

variable {Z : Scheme.{u}} (p : Z ⟶ toricScheme K)
variable (c : wallCurve K w ⟶ Z) (hc : c ≫ p = wallCurveInclusion K w)

private abbrev f := p ≫ toricStructureMap K
private abbrev g := c ≫ f K p
private abbrev U (i : MaximalChart) := p ⁻¹ᵁ toricCechChartOpen K i
private abbrev V (i : MaximalChart) := c ⁻¹ᵁ U K p i
private abbrev A := schemeSectionsOver K (f K p)
private abbrev B := schemeSectionsOver K (g K w p c)

include hc in
theorem liftedWall_ground_eq : g K w p c = wallStructureMap K w := by
  change c ≫ (p ≫ toricStructureMap K) = wallCurveInclusion K w ≫ toricStructureMap K
  rw [← Category.assoc, hc]

include hc in
private theorem wallOverlap_le_liftPreimage : W K w ≤ (T w).inf (V K w p c) := by
  rw [show (T w).inf (V K w p c) = V K w p c (wallChart w 0) ⊓ V K w p c (wallChart w 1) by simp [T]]
  exact le_inf ((Finset.inf_le (show (0 : Fin 2) ∈ pair by simp [pair])).trans
    (wallAffineCechOpen_le_liftPreimage K p w c hc 0))
    ((Finset.inf_le (show (1 : Fin 2) ∈ pair by simp [pair])).trans
      (wallAffineCechOpen_le_liftPreimage K p w c hc 1))

set_option backward.isDefEq.respectTransparency false in
private def wallOverlapRefinedPullback :
    (A K p).obj (op ((T w).inf (U K p))) →ₐ[K] (B K w p c).obj (op (W K w)) :=
  let q := ((schemeSectionsOverPullback K (f K p) c).app (op ((T w).inf (U K p)))).hom
  let r := ((B K w p c).map (eqToHom (congrArg op (schemePreimage_cechInf c (U K p) (T w))))).hom
  let s := ((B K w p c).map (homOfLE (wallOverlap_le_liftPreimage K w p c hc)).op).hom
  s.comp (r.comp q)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallOverlapRefinedPullback_evaluation :
    (wallLaurentEvaluationOfGround K w (g K w p c) (liftedWall_ground_eq K w p c hc)).comp
      (wallOverlapRefinedPullback K w p c hc) = liftedWallLaurentSectionEvaluation K p w c hc := by
  let q := wallLaurentCurveMap K w
  let U₀ := (T w).inf (U K p)
  let U₁ := (T w).inf (V K w p c)
  let h₁ : c ⁻¹ᵁ U₀ = U₁ := schemePreimage_cechInf c (U K p) (T w)
  let h₂ : W K w ≤ U₁ := wallOverlap_le_liftPreimage K w p c hc
  let h := h₂.trans h₁.symm.le
  let q₂ := g K w p c
  have hg : q₂ = wallStructureMap K w := liftedWall_ground_eq K w p c hc
  have hApp : c.appLE U₀ (c ⁻¹ᵁ U₀) le_rfl ≫
      (wallCurve K w).presheaf.map (homOfLE h₁.symm.le).op ≫
      (wallCurve K w).presheaf.map (homOfLE h₂).op = c.appLE U₀ (W K w) h := by
    rw [← Category.assoc, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
  have hComp : ∀ x, wallOverlapRefinedPullback K w p c hc x = c.appLE U₀ (W K w) h x :=
    fun x => ConcreteCategory.congr_hom hApp x
  letI : IsOpenImmersion q := by
    letI : IsOpenImmersion (wallLaurentLeft K) := wallLaurentLeft_isOpenImmersion K
    change IsOpenImmersion (wallLaurentLeft K ≫ wallAffineChart K w 0)
    letI : IsOpenImmersion (wallAffineChart K w 0) := wallAffineChart_isOpenImmersion K w 0
    infer_instance
  have hq : ⊤ ≤ q ⁻¹ᵁ W K w := by
    have he : q.opensRange = W K w := wallLaurentCurveMap_opensRange_eq K w
    rw [← he, ← q.image_top_eq_opensRange, q.preimage_image_eq]
  have hcq : ⊤ ≤ (q ≫ c) ⁻¹ᵁ U₀ := by
    rw [Scheme.Hom.comp_preimage]
    exact hq.trans (q.preimage_mono h)
  have hqG : q ≫ q₂ = Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
    change wallLaurentCurveMap K w ≫ q₂ = _
    have hWall : wallAffineChart K w 0 ≫ wallStructureMap K w =
        Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := wallAffineChart_comp_structureMap K w 0
    rw [hg, ← wallLaurentProjection_comp_affineChart K w 0, Category.assoc, hWall, wallLaurentProjection_eq_specMap]
    exact specMap_comp_affineGround K (wallLaurentAffineEvaluation K 0)
  apply AlgHom.ext
  intro x
  change wallLaurentEvaluationOfGround K w q₂ hg (wallOverlapRefinedPullback K w p c hc x) = _
  rw [wallLaurentEvaluationOfGround_affine K w q₂ hg hq hqG, hComp]
  exact schemeAffineSectionEvaluation_appLE K (f K p) c q U₀ (W K w) h hq hcq hqG x

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Tracing a cotangent class after restriction to the wall's two
standard opens gives the direct trace on the lifted Laurent curve. -/
theorem liftedWallCotangentCechTrace_eq_refinedPullback
    (x : ModulePresheafCechHOne (schemeCotangentPresheaf K (f K p)) (U K p)) :
    wallAffineCotangentCechTraceOfGround K w (g K w p c) (liftedWall_ground_eq K w p c hc)
      (modulePresheafCechRefinementHOne (schemeCotangentPresheaf K (g K w p c)) (V K w p c)
        (wallAffineCechOpen K w) (wallChart w) (wallAffineCechOpen_le_liftPreimage K p w c hc)
        (schemeCotangentCechHOnePullback (K := K) (p := c) (U := U K p) (f := f K p) x)) =
    liftedWallCotangentCechTrace K p w c hc x := by
  let P := schemeCotangentPresheaf K (f K p)
  let P' := schemeCotangentPresheaf K (g K w p c)
  let b := cechOneBoundaries (modulePresheafCechDifferentialZero P (U K p))
    (modulePresheafCechDifferentialOne P (U K p)) (modulePresheafCech_square P (U K p))
  obtain ⟨z, rfl⟩ := b.range.mkQ_surjective x
  let F := schemeCotangentPresheafCechPullback K (f K p) c (U K p) ≫ cechPreimageComparison c P' (U K p)
  let h := wallAffineCechOpen_le_liftPreimage K p w c hc
  let hg := liftedWall_ground_eq K w p c hc
  change wallAffineCotangentCechTraceOfGround K w (g K w p c) hg
    (modulePresheafCechRefinementHOne P' (V K w p c) (wallAffineCechOpen K w) (wallChart w) h
      (modulePresheafCechHOneMap F (Submodule.Quotient.mk z))) =
      liftedWallCotangentCechTrace K p w c hc (Submodule.Quotient.mk z)
  simp only [modulePresheafCechHOneMap_apply_mk, modulePresheafCechRefinementHOne_apply_mk]
  let z' := modulePresheafCechRefinementCyclesOne P' (V K w p c) (wallAffineCechOpen K w) (wallChart w) h
    (modulePresheafCechCyclesOneMap F z)
  refine (wallAffineCotangentCechTraceOfGround_mk K w (g K w p c) hg z').trans ?_
  let q := ((schemeSectionsOverPullback K (f K p) c).app (op ((T w).inf (U K p)))).hom
  let r := ((B K w p c).map (eqToHom (congrArg op (schemePreimage_cechInf c (U K p) (T w))))).hom
  let s := ((B K w p c).map (homOfLE (wallOverlap_le_liftPreimage K w p c hc)).op).hom
  let e := wallLaurentEvaluationOfGround K w (g K w p c) hg
  let a := z.val (wallChart w 0) (wallChart w 1)
  change wallLaurentCotangentTrace K
    (cotangentOfAlgHom e (cotangentOfAlgHom s (cotangentOfAlgHom r (cotangentOfAlgHom q a)))) =
    wallLaurentCotangentTrace K (cotangentOfAlgHom (liftedWallLaurentSectionEvaluation K p w c hc) a)
  have he := wallOverlapRefinedPullback_evaluation K w p c hc
  apply congrArg (wallLaurentCotangentTrace K)
  calc
    _ = cotangentOfAlgHom e (cotangentOfAlgHom s (cotangentOfAlgHom (r.comp q) a)) :=
      congrArg (fun y => cotangentOfAlgHom e (cotangentOfAlgHom s y))
        (DFunLike.congr_fun (cotangentOfAlgHom_comp q r) a).symm
    _ = cotangentOfAlgHom e (cotangentOfAlgHom (s.comp (r.comp q)) a) :=
      congrArg (cotangentOfAlgHom e) (DFunLike.congr_fun (cotangentOfAlgHom_comp (r.comp q) s) a).symm
    _ = cotangentOfAlgHom (e.comp (s.comp (r.comp q))) a :=
      (DFunLike.congr_fun (cotangentOfAlgHom_comp (s.comp (r.comp q)) e) a).symm
    _ = _ := DFunLike.congr_fun (congrArg cotangentOfAlgHom he) a

end

end Uniruledness.AbelianCover
