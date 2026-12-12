import Uniruledness.AbelianCover.CotangentCechPreimagePullback
import Uniruledness.AbelianCover.LiftedWallCotangentCechTrace

/-!
# Cotangent wall traces are constant on pulled-back base classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {Z : Scheme.{u}}
variable (p : Z ⟶ toricScheme K) (w : WallIndex)
variable (c c' : wallCurve K w ⟶ Z)
variable (hc : c ≫ p = wallCurveInclusion K w) (hc' : c' ≫ p = wallCurveInclusion K w)

private abbrev f := toricStructureMap K
private abbrev U := toricCechChartOpen K
private abbrev P := schemeCotangentPresheaf K (f K)
private abbrev V (i : MaximalChart) := p ⁻¹ᵁ U K i

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback classes from the base have equal cotangent traces on
two lifts of the same wall. -/
theorem liftedWallCotangentCechTrace_baseIndependent
    (x : ModulePresheafCechHOne (P K) (U K)) :
    liftedWallCotangentCechTrace K p w c hc
      (schemeCotangentCechHOnePullback (K := K) (p := p) (U := U K) (f := f K) x) =
    liftedWallCotangentCechTrace K p w c' hc'
      (schemeCotangentCechHOnePullback (K := K) (p := p) (U := U K) (f := f K) x) := by
  let b := cechOneBoundaries (modulePresheafCechDifferentialZero (P K) (U K))
    (modulePresheafCechDifferentialOne (P K) (U K)) (modulePresheafCech_square (P K) (U K))
  obtain ⟨y, rfl⟩ := b.range.mkQ_surjective x
  let T : Finset MaximalChart := {wallChart w 0, wallChart w 1}
  let A := schemeSectionsOver K (p ≫ f K)
  let q := ((schemeSectionsOverPullback K (f K) p).app (op (T.inf (U K)))).hom
  let r := (A.map (eqToHom (congrArg op (schemePreimage_cechInf p (U K) T)))).hom
  let e := liftedWallLaurentSectionEvaluation K p w c hc
  let e' := liftedWallLaurentSectionEvaluation K p w c' hc'
  let F := schemeCotangentPresheafCechPullback K (f K) p (U K) ≫
    cechPreimageComparison p (schemeCotangentPresheaf K (p ≫ f K)) (U K)
  change liftedWallCotangentCechTrace K p w c hc (modulePresheafCechHOneMap F (Submodule.Quotient.mk y)) =
    liftedWallCotangentCechTrace K p w c' hc' (modulePresheafCechHOneMap F (Submodule.Quotient.mk y))
  simp only [modulePresheafCechHOneMap_apply_mk]
  let z := y.val (wallChart w 0) (wallChart w 1)
  change wallLaurentCotangentTrace K (cotangentOfAlgHom e (cotangentOfAlgHom r (cotangentOfAlgHom q z))) =
    wallLaurentCotangentTrace K (cotangentOfAlgHom e' (cotangentOfAlgHom r (cotangentOfAlgHom q z)))
  have he : e.comp (r.comp q) = e'.comp (r.comp q) :=
    liftedWallLaurentSectionEvaluation_baseIndependent K p w c hc c' hc'
  have hMap (a : (A.obj (op (T.inf (V K p)))) →ₐ[K] LaurentPolynomial K) :
      cotangentOfAlgHom a (cotangentOfAlgHom r (cotangentOfAlgHom q z)) =
        cotangentOfAlgHom (a.comp (r.comp q)) z := by
    exact (congrArg (cotangentOfAlgHom a) (DFunLike.congr_fun (cotangentOfAlgHom_comp q r) z).symm).trans
      (DFunLike.congr_fun (cotangentOfAlgHom_comp (r.comp q) a) z).symm
  rw [hMap e, hMap e', he]

end

end Uniruledness.AbelianCover
