import Uniruledness.AbelianCover.ProperIntegralCurveFiniteFibers
import Uniruledness.AbelianCover.RationalWallMapParameter
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finiteness of extended rational maps from proper integral curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

/-- A proper dominant map of integral curves is finite, by finiteness
of its closed fibers and the proper quasi-finite theorem. -/
theorem properDominantIntegralCurveMap_isFinite
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hX : ∀ x : X, coheight x ≤ 1) (hY : ∀ y : Y, coheight y ≤ 1)
    (hYnontrivial : ∃ y : Y, y ≠ genericPoint Y) : IsFinite f := by
  letI : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f
    (properDominantIntegralCurve_finite_fibers f hX hY hYnontrivial)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

variable (K : Type u) [Field K] (w : WallIndex)

local instance properWallIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance properWallChartImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

/-- The geometric projective line has dimension at most one, checked
on its two polynomial affine charts. -/
theorem wallCurve_coheight_le_one (y : wallCurve K w) : coheight y ≤ 1 := by
  obtain ⟨e,p,rfl⟩ := wallAffineCharts_jointlySurjective K w y
  rw [coheight_eq_of_isOpenImmersion (wallAffineChart K w e), ← idealHeight_eq_coheight]
  letI : p.asIdeal.IsPrime := p.isPrime
  have h := (Ring.krullDimLE_iff (R := Polynomial K) (n := 1)).mp inferInstance
  exact WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans h)

/-- The geometric projective line has a point besides the generic
point: the origin of its first affine chart. -/
theorem wallCurve_exists_nonGeneric : ∃ y : wallCurve K w, y ≠ genericPoint (wallCurve K w) := by
  refine ⟨wallEndpoint K w 0,?_⟩
  intro h
  have h' : wallChartOrigin K = genericPoint (Spec (CommRingCat.of (Polynomial K))) :=
    (wallAffineChart K w 0).isOpenEmbedding.injective
      (h.trans (genericPoint_eq_of_isOpenImmersion (wallAffineChart K w 0)).symm)
  rw [genericPoint_eq_bot_of_affine] at h'
  have hp := congrArg (fun p : Spec (CommRingCat.of (Polynomial K)) => p.asIdeal) h'
  exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hp)

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g] (v : X.functionField)

/-- A transcendental rational function on a proper integral curve
whose local rings are valuation rings has a finite dominant extension
to the projective line. -/
theorem properValuationCurve_finiteRationalWallMap
    (hv : v ≠ 0) (hVal : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hDim : ∀ x : X, coheight x ≤ 1)
    (hTrans : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)) :
    ∃ (f : X ⟶ wallCurve K w) (hf : IsDominant f),
      letI := hf
      IsFinite f ∧ f ≫ wallStructureMap K w = g ∧
        dominantFunctionFieldMap f (wallRationalParameter K w : (wallCurve K w).functionField) = v := by
  obtain ⟨f,hDom,hbase,hparam⟩ := rationalWallMap_exists_dominant_of_valuation_stalks K g w v hv hVal hTrans
  letI := hDom
  letI : IsProper (f ≫ wallStructureMap K w) := hbase.symm ▸ ‹IsProper g›
  letI : IsSeparated (wallStructureMap K w) := wallStructureMap_separated K w
  letI : IsProper f := IsProper.of_comp f (wallStructureMap K w)
  have hFin := properDominantIntegralCurveMap_isFinite f hDim (wallCurve_coheight_le_one K w)
    (wallCurve_exists_nonGeneric K w)
  exact ⟨f,hDom,hFin,hbase,hparam⟩

include w in
/-- The principal divisor of a nonzero transcendental rational
function on a proper valuation-stalk curve has degree zero. -/
theorem properValuationCurve_principal_degree_zero_transcendental
    (hv : v ≠ 0) (hVal : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hDim : ∀ x : X, coheight x ≤ 1)
    (hTrans : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)) :
    AlgebraicCycle.degree g (rationalFunctionCycle v) = 0 := by
  obtain ⟨f,hDom,hFin,hbase,hparam⟩ := properValuationCurve_finiteRationalWallMap K w g v hv hVal hDim hTrans
  letI := hDom
  letI := hFin
  rw [← hbase, ← hparam]
  exact finiteWallCurveMap_principal_degree_zero K w f

end

end Uniruledness.AbelianCover
