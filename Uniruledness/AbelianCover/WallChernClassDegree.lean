import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AbelianCover.WallDerivedCotangentTrace
import Uniruledness.AppendixA.WallSectionDegrees

/-!
# The Laurent trace of a geometric wall line's first Chern class
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {w : WallIndex} {M : (wallCurve K w).Modules}

local instance wallChernAffineImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

local instance wallChernLaurentImmersion : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

local instance wallChernProjectionImmersion (e : Fin 2) : IsOpenImmersion (wallLaurentProjection K e) := by
  letI : IsOpenImmersion (wallLaurentProjection K e ≫ wallAffineChart K 0 e) :=
    (wallLaurentProjection_comp_affineChart K 0 e).symm ▸ inferInstanceAs (IsOpenImmersion (wallLaurentCurveMap K 0))
  exact IsOpenImmersion.of_comp (wallLaurentProjection K e) (wallAffineChart K 0 e)

/-- The geometric affine wall trivializations give section frames on
the two actual affine opens. -/
def wallAffineCechLineFrames (E : WallAffineFrames K M) (e : Fin 2) :
    SchemeLineFrame M (wallAffineCechOpen K w e) :=
  schemeLineFrameOfOpenImmersionTrivialization M (wallAffineChart K w e) (wallAffineRestrictFrame K E e)

private abbrev U := wallAffineCechOpen K w
private abbrev f := wallStructureMap K w
private abbrev pair := ({0, 1} : Finset (Fin 2))
private abbrev W := pair.inf (U K (w := w))

set_option maxHeartbeats 9300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the transition coefficient of the two section frames
on the Laurent overlap gives their geometric change-of-frame unit. -/
theorem wallAffineCechLineFrames_transition (E : WallAffineFrames K M) :
    Units.map (wallLaurentCechEvaluation K w).toMonoidHom
      ((schemeLineFrameTransitions M (U K (w := w)) (wallAffineCechLineFrames K E) K (f K (w := w))).unit 0 1) =
      specStructureModuleIsoUnit ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0)) := by
  let q := wallLaurentCurveMap K w
  let X := wallCurve K w
  let D := wallLaurentRestrictFrame K E
  let F := wallAffineCechLineFrames K E
  let d := (schemeLineFrameTransitions M (U K (w := w)) F K (f K (w := w))).unit 0 1
  let a : Γ(X, W K (w := w)) := d.val
  have hQ : q.opensRange = W K (w := w) := wallLaurentCurveMap_opensRange_eq K w
  have hW (i : Fin 2) : W K (w := w) ≤ U K (w := w) i := by
    apply Finset.inf_le
    fin_cases i <;> simp [pair]
  let r : op (W K (w := w)) ⟶ op q.opensRange := (homOfLE hQ.le).op
  let b : Γ(X, q.opensRange) := X.presheaf.map r a
  have hStep (i : Fin 2) :
      moduleSectionRestriction M ((hQ.le).trans (hW i)) (F i).sectionValue =
        (schemeLineFrameOfOpenImmersionTrivialization M q (D i)).sectionValue :=
    schemeLineFrameOfOpenImmersionTrivialization_restrict_factorization M
      (wallLaurentProjection K i) (wallAffineChart K w i) q
      (wallLaurentProjection_comp_affineChart K w i) (wallAffineRestrictFrame K E i) (hQ.le.trans (hW i))
  have hA : a • moduleSectionRestriction M (hW 0) (F 0).sectionValue =
      moduleSectionRestriction M (hW 1) (F 1).sectionValue :=
    schemeLineFrameTransitions_unit_smul M (U K (w := w)) F K (f K (w := w)) 0 1
  have hB := congrArg (moduleSectionRestriction M hQ.le) hA
  change M.val.map r (a • moduleSectionRestriction M (hW 0) (F 0).sectionValue) =
    moduleSectionRestriction M hQ.le (moduleSectionRestriction M (hW 1) (F 1).sectionValue) at hB
  rw [M.val.map_smul] at hB
  change b • moduleSectionRestriction M hQ.le (moduleSectionRestriction M (hW 0) (F 0).sectionValue) =
    moduleSectionRestriction M hQ.le (moduleSectionRestriction M (hW 1) (F 1).sectionValue) at hB
  rw [moduleSectionRestriction_comp, moduleSectionRestriction_comp, hStep 0, hStep 1] at hB
  have hCoeff := schemeLineFrameOfOpenImmersionTrivialization_changeCoefficient M q (D 0) (D 1) b hB
  have hFrames : (wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0) =
      (D 1).symm ≪≫ D 0 := by
    rw [← wallLaurentRestrictFrame_pullback K E 1, ← wallLaurentRestrictFrame_pullback K E 0]
    apply Iso.ext
    simp [openFramePullback, D]
  have hMap :
      (q.appIso ⊤).hom (X.presheaf.map (eqToHom q.image_top_eq_opensRange).op b) =
        q.appLE (W K (w := w)) ⊤ (by
          rw [← hQ, ← q.image_top_eq_opensRange, q.preimage_image_eq]) a := by
    let V := q ''ᵁ (⊤ : (Spec (CommRingCat.of (LaurentPolynomial K))).Opens)
    have hV : V ≤ q.opensRange := q.image_top_eq_opensRange.le
    change (q.appIso ⊤).hom (X.presheaf.map (homOfLE hV).op (X.presheaf.map r a)) = _
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]
  rw [hFrames]
  apply Units.ext
  change wallLaurentCechEvaluation K w a =
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).hom
      (((D 1).inv ≫ (D 0).hom).app ⊤ (1 : Γ(Spec (CommRingCat.of (LaurentPolynomial K)), ⊤)))
  rw [wallLaurentCechEvaluation_apply, ← hMap, hCoeff]

/-- The actual geometric wall Chern class has trace equal to the wall degree. -/
theorem wallAffineCotangentChernClass_degree (E : WallAffineFrames K M) :
    wallAffineCotangentCechTrace K w
      (schemeLineFrameChernClass M K (wallStructureMap K w) (wallAffineCechOpen K w)
        (wallAffineCechLineFrames K E)) =
      (wallLineBundleDegree K E : K) := by
  unfold schemeLineFrameChernClass
  rw [wallAffineCotangentCechTrace_unitClass, wallAffineCechLineFrames_transition K E]
  exact wallLineBundle_cotangentTrace_degree K E

/-- The trace in derived cotangent cohomology evaluates the line degree. -/
theorem wallDerivedCotangentChernClass_degree (E : WallAffineFrames K M) :
    wallDerivedCotangentTrace K w (wallAffineCotangentDerivedHOneEquiv K w
      (schemeLineFrameChernClass M K (wallStructureMap K w) (wallAffineCechOpen K w)
        (wallAffineCechLineFrames K E))) =
      (wallLineBundleDegree K E : K) :=
  (wallDerivedCotangentTrace_compare K w _).trans (wallAffineCotangentChernClass_degree K E)

end

end Uniruledness.AbelianCover
