import Mathlib.RingTheory.Ideal.Quotient.Operations
import Uniruledness.AbelianCover.ToricCechComplexInFrames

/-!
# Principal section equations on all toric affine intersections
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]
variable {e : InvariantDivisor} (σ : ToricSection R e)

private theorem commonRays_subset_chart {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i :=
  fun _ ha => mem_cechCommonRays.mp ha i hi

private theorem commonRays_subset_face {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun _ ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

/-- The equation of the section on a common face, in a containing chart's frame. -/
def toricSectionCechEquation (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    ChartRing R (cechCommonRays J) :=
  restrictChartRing R (commonRays_subset_chart hi) (σ.onChart i)

theorem toricSectionCechEquation_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (i : MaximalChart) (hi : i ∈ J) :
    restrictCechFace R h (toricSectionCechEquation R σ J i hi) = toricSectionCechEquation R σ T i (h hi) := by
  exact (AlgHom.congr_fun (restrictChartRing_comp R (commonRays_subset_chart hi) (commonRays_subset_face h))
    (σ.onChart i)).symm

/-- In the torus frame every restricted equation has the global Laurent expansion. -/
theorem toricSectionCechEquation_toTorus (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    sectionOnTorus R e i (cechCommonRays J) (toricSectionCechEquation R σ J i hi) = σ.toTorus := by
  rw [toricSectionCechEquation, sectionOnTorus_restrict, σ.toTorus_onChart]

theorem toricSectionCechEquation_ne_zero (hσ : σ.toTorus ≠ 0)
    (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    toricSectionCechEquation R σ J i hi ≠ 0 := by
  intro hz
  apply hσ
  rw [← toricSectionCechEquation_toTorus R σ J i hi, hz, map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem toricSectionCechEquation_transition (J : Finset MaximalChart) (i j : MaximalChart)
    (hi : i ∈ J) (hj : j ∈ J) :
    (cechChangeFrame R e J i j hi hj : ChartRing R (cechCommonRays J)) * toricSectionCechEquation R σ J j hj =
      toricSectionCechEquation R σ J i hi := by
  apply sectionOnTorus_injective R e i (cechCommonRays J)
  rw [cechChangeFrame, sectionOnTorus_transition,
    toricSectionCechEquation_toTorus R σ J j hj, toricSectionCechEquation_toTorus R σ J i hi]

def toricSectionCechIdeal (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Ideal (ChartRing R (cechCommonRays J)) := Ideal.span {toricSectionCechEquation R σ J i hi}

theorem toricSectionCechIdeal_eq (J : Finset MaximalChart) (i j : MaximalChart)
    (hi : i ∈ J) (hj : j ∈ J) : toricSectionCechIdeal R σ J i hi = toricSectionCechIdeal R σ J j hj := by
  unfold toricSectionCechIdeal
  rw [← toricSectionCechEquation_transition R σ J i j hi hj]
  exact Ideal.span_singleton_mul_left_unit (cechChangeFrame R e J i j hi hj).isUnit _

theorem toricSectionCechIdeal_map {J T : Finset MaximalChart} (h : J ⊆ T)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) :
    (toricSectionCechIdeal R σ J i hi).map (restrictCechFace R h).toRingHom = toricSectionCechIdeal R σ T j hj := by
  rw [← toricSectionCechIdeal_eq R σ T i j (h hi) hj]
  unfold toricSectionCechIdeal
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun q : ChartRing R (cechCommonRays T) => Ideal.span {q})
    (toricSectionCechEquation_restrict R σ h i hi)

/-- The actual quotient by the section equation inherits ring restriction
even when the two faces use different local frames. -/
def toricSectionCechQuotientRes {J T : Finset MaximalChart} (h : J ⊆ T)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) :
    (ChartRing R (cechCommonRays J) ⧸ toricSectionCechIdeal R σ J i hi) →ₐ[R]
      (ChartRing R (cechCommonRays T) ⧸ toricSectionCechIdeal R σ T j hj) :=
  Ideal.quotientMapₐ (toricSectionCechIdeal R σ T j hj) (restrictCechFace R h)
    (Ideal.map_le_iff_le_comap.mp (toricSectionCechIdeal_map R σ h i j hi hj).le)

theorem toricSectionCechQuotientRes_mk {J T : Finset MaximalChart} (h : J ⊆ T)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) (x : ChartRing R (cechCommonRays J)) :
    toricSectionCechQuotientRes R σ h i j hi hj (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (restrictCechFace R h x) :=
  Ideal.quotient_map_mkₐ _ _ _

theorem toricSectionCechEquation_exact (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Function.Exact (LinearMap.mulLeft (ChartRing R (cechCommonRays J)) (toricSectionCechEquation R σ J i hi))
      (Ideal.Quotient.mkₐ (ChartRing R (cechCommonRays J)) (toricSectionCechIdeal R σ J i hi)).toLinearMap := by
  intro x
  change Ideal.Quotient.mk (toricSectionCechIdeal R σ J i hi) x = 0 ↔
    ∃ y, toricSectionCechEquation R σ J i hi * y = x
  rw [Ideal.Quotient.eq_zero_iff_mem, toricSectionCechIdeal, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

end

end Uniruledness.AbelianCover
