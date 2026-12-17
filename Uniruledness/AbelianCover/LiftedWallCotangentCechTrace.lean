import Uniruledness.AbelianCover.CotangentCechUnitTransitions
import Uniruledness.AbelianCover.LiftedWallAffineSectionEvaluation
import Uniruledness.AbelianCover.ToricWallChernTrace

/-!
# Cotangent Čech traces along the lifted wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {Z : Scheme.{u}}
variable (p : Z ⟶ toricScheme K) (w : WallIndex) (c : wallCurve K w ⟶ Z)
variable (hc : c ≫ p = wallCurveInclusion K w)

private abbrev P := schemeCotangentPresheaf K (p ≫ toricStructureMap K)
private abbrev U (i : MaximalChart) := p ⁻¹ᵁ toricCechChartOpen K i
private abbrev J := ({wallChart w 0, wallChart w 1} : Finset MaximalChart)

/-- Evaluate a cotangent 1-cochain on the Laurent overlap of the lifted wall. -/
def liftedWallCotangentTraceOnCochains :
    ModulePresheafCechOne (P K p) (U K p) →ₗ[K] K where
  toFun z := wallLaurentCotangentTrace K
    (cotangentOfAlgHom (liftedWallLaurentSectionEvaluation K p w c hc) (z (wallChart w 0) (wallChart w 1)))
  map_add' x y := by
    let q := (wallLaurentCotangentTrace K).comp (cotangentOfAlgHom (liftedWallLaurentSectionEvaluation K p w c hc))
    exact q.map_add (x (wallChart w 0) (wallChart w 1)) (y (wallChart w 0) (wallChart w 1))
  map_smul' a x := by
    let q := (wallLaurentCotangentTrace K).comp (cotangentOfAlgHom (liftedWallLaurentSectionEvaluation K p w c hc))
    exact q.map_smul a (x (wallChart w 0) (wallChart w 1))

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem liftedWallCotangentTrace_restrict (e : Fin 2)
    (x : ModulePresheafCechSection (P K p) (U K p) {wallChart w e}) :
    wallLaurentCotangentTrace K (cotangentOfAlgHom
      (liftedWallLaurentSectionEvaluation K p w c hc)
      (modulePresheafCechRes (P K p) (U K p)
        (Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w e)) x)) = 0 := by
  let h : (J w).inf (U K p) ≤ ({wallChart w e} : Finset MaximalChart).inf (U K p) :=
    Finset.le_inf fun i hi => Finset.inf_le (Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w e) hi)
  let r := ((schemeSectionsOver K (p ≫ toricStructureMap K)).map (homOfLE h).op).hom
  let q := liftedWallLaurentSectionEvaluation K p w c hc
  let a := wallLaurentAffineEvaluation K e
  let b := liftedWallAffineSectionEvaluation K p w c hc e
  have hAlg : q.comp r = a.comp b := liftedWallSectionEvaluation_restrict K p w c hc e
  have hMap := (cotangentOfAlgHom_comp r q).symm.trans
    ((congrArg cotangentOfAlgHom hAlg).trans (cotangentOfAlgHom_comp b a))
  change wallLaurentCotangentTrace K (cotangentOfAlgHom q (cotangentOfAlgHom r x)) = 0
  exact (congrArg (wallLaurentCotangentTrace K) (DFunLike.congr_fun hMap x)).trans
    (wallLaurentAffineEvaluation_trace_zero K e (cotangentOfAlgHom b x))

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
theorem liftedWallCotangentTrace_coboundary (z : ModulePresheafCechZero (P K p) (U K p)) :
    liftedWallCotangentTraceOnCochains K p w c hc
      (modulePresheafCechDifferentialZero (P K p) (U K p) z) = 0 := by
  let q := liftedWallLaurentSectionEvaluation K p w c hc
  let h₀ := Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w 0)
  let h₁ := Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w 1)
  change wallLaurentCotangentTrace K (cotangentOfAlgHom q
    (modulePresheafCechRes (P K p) (U K p) h₁ (z (wallChart w 1)) -
      modulePresheafCechRes (P K p) (U K p) h₀ (z (wallChart w 0)))) = 0
  rw [map_sub, map_sub, liftedWallCotangentTrace_restrict K p w c hc 1,
    liftedWallCotangentTrace_restrict K p w c hc 0, sub_self]

/-- The trace along an actual lifted wall is a linear functional on
first cotangent Čech cohomology of the preimage cover. -/
def liftedWallCotangentCechTrace :
    ModulePresheafCechHOne (P K p) (U K p) →ₗ[K] K :=
  (cechOneBoundaries
      (modulePresheafCechDifferentialZero (P K p) (U K p))
      (modulePresheafCechDifferentialOne (P K p) (U K p))
      (modulePresheafCech_square (P K p) (U K p))).range.liftQ
    ((liftedWallCotangentTraceOnCochains K p w c hc).domRestrict
      (modulePresheafCechDifferentialOne (P K p) (U K p)).ker) (by
        rintro _ ⟨z, rfl⟩
        exact LinearMap.mem_ker.mpr (liftedWallCotangentTrace_coboundary K p w c hc z))

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The trace of a transition class is the logarithmic trace of its
restriction to the Laurent overlap of the lifted wall. -/
theorem liftedWallCotangentCechTrace_unitClass
    (d : CechUnitTransitions (schemeSectionsOver K (p ≫ toricStructureMap K)) (U K p)) :
    liftedWallCotangentCechTrace K p w c hc (cotangentCechUnitClass _ _ d) =
      wallLaurentCotangentTrace K (unitDLog K (Units.map
        (liftedWallLaurentSectionEvaluation K p w c hc).toMonoidHom (d.unit (wallChart w 0) (wallChart w 1)))) := by
  change wallLaurentCotangentTrace K (cotangentOfAlgHom _
    (unitDLog K (d.unit (wallChart w 0) (wallChart w 1)))) = _
  exact congrArg (wallLaurentCotangentTrace K) (cotangentOfAlgHom_unitDLog K _ _)

end

end Uniruledness.AbelianCover
