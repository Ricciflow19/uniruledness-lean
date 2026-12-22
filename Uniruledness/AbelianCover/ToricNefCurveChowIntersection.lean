import Uniruledness.AbelianCover.FanChowGradedProducts

/-!
# The geometric Cartier action on the full actual curve Chow group
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance curveIntersectionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance curveIntersectionProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance curveIntersectionNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk
local instance curveIntersectionCompact : CompactSpace (toricScheme K) := toricScheme_compactSpace K

variable (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

/-- The Cartier intersection of a nef line with an actual curve Chow
class, taking values in the genuine zero-cycle Chow group. -/
def toricNefCurveChowIntersection : ToricCurveChowGroup K →+ ToricZeroChowGroup K :=
  (toricZeroChowDegreeEquiv K).symm.toAddMonoidHom.comp (toricCurveChowNefDegree K b hb)

variable (C : ToricIntegralClosedCurve K)

local instance curveSectionIntegral : IsIntegral C.toScheme := C.integral
local instance curveSectionNoetherian : IsNoetherian C.toScheme := C.noetherian
local instance curveSectionClosed : IsClosedImmersion C.inclusion := C.closedImmersion
local instance curveSectionProper : IsProper (C.inclusion ≫ toricStructureMap K) := C.proper K

/-- The actual zero-cycle obtained by cutting a genuine closed
integral curve with a common nonvanishing toric section. -/
def toricClosedCurveSectionZeroCycle (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback C.inclusion b.toModule s ≠ 0) :
    geometricZeroCycles (toricScheme K) :=
  ⟨AlgebraicCycle.map C.inclusion (fun _ => ()) (fun _ => ())
    (toricPulledBackSectionCartier K C.inclusion b s hs).toCycle,
    closedImmersion_cycle_map_mem_geometricZeroCycles C.inclusion
      (residueDegree_one_closedImmersion C.inclusion) _
      (toricPulledBackSectionCartier_mem_zeroCycles K C.inclusion b s hs C.coheight_le_one)⟩

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every genuine integral closed curve, the Cartier action is
represented by the actual zero-cycle of any common section whose
pullback is nonzero. -/
theorem toricNefCurveChowIntersection_class
    (s : Γ(b.toModule,⊤)) (hs : schemeGlobalSectionPullback C.inclusion b.toModule s ≠ 0) :
    toricNefCurveChowIntersection K b hb (toricCurveChowClass K (toricIntegralCurveCycle K C)) =
      toricZeroChowClass K (toricClosedCurveSectionZeroCycle K b C s hs) := by
  apply toricZeroChowDegree_injective K
  rw [toricZeroChowDegree_class]
  change toricZeroChowDegreeEquiv K ((toricZeroChowDegreeEquiv K).symm
    (toricCurveChowNefDegree K b hb (toricCurveChowClass K (toricIntegralCurveCycle K C)))) = _
  rw [AddEquiv.apply_symm_apply,toricCurveChowNefDegree_class]
  change toricClosedCurveNefDegree K C b hb =
    AlgebraicCycle.degree (toricStructureMap K) (AlgebraicCycle.map C.inclusion (fun _ => ()) (fun _ => ())
      (toricPulledBackSectionCartier K C.inclusion b s hs).toCycle)
  rw [closedImmersion_zeroCycle_degree K C.inclusion (toricStructureMap K) _
    (toricPulledBackSectionCartier_mem_zeroCycles K C.inclusion b s hs C.coheight_le_one)]
  exact toricNefCurvePullbackDegree_common_section K C.inclusion b
    (C.inclusion ≫ toricStructureMap K) C.coheight_le_one hb s hs

/-- The zero-cycle Chow group comparison with the normalized fan
top class. -/
def toricGeometricFanTopClass : ToricZeroChowGroup K →+ FanChowRing where
  toFun z := toricZeroChowDegree K z • chowBasisElement 7
  map_zero' := by simp
  map_add' z w := by simp [add_smul]

/-- Multiplication by each nef divisor generator in the fan ring
agrees with geometric Cartier intersection on the entire curve
Chow group. -/
theorem toricNefCurveChowIntersection_fan (k : Fin 3) (z : ToricCurveChowGroup K) :
    toricGeometricFanTopClass K
      (toricNefCurveChowIntersection K (toricNefBasisAlgebraicLine K k)
        (toricNefBasisAlgebraicLine_nonnegative K k) z) =
      chowGenerator k * (toricGeometricFanCurveEquiv K z).val := by
  rw [chowGenerator_mul_fanChowCurves,toricGeometricFanCurveEquiv_pairing]
  change toricZeroChowDegreeEquiv K ((toricZeroChowDegreeEquiv K).symm
    (toricCurveChowNefDegree K (toricNefBasisAlgebraicLine K k)
      (toricNefBasisAlgebraicLine_nonnegative K k) z)) • chowBasisElement 7 = _
  rw [AddEquiv.apply_symm_apply]
  rfl

end

end Uniruledness.AbelianCover
