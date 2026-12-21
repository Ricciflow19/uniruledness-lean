import Uniruledness.AbelianCover.ToricGlobalSectionNonvanishing
import Uniruledness.AbelianCover.GlobalSectionFramePullbackCoefficients
import Uniruledness.AbelianCover.ToricIntegralCurveDegrees

/-!
# A common toric section in the pulled-back chart frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {Y : Scheme.{u}} [IsIntegral Y]
    (g : Y ⟶ toricScheme K) (b : ToricLineBundle K)

local instance pulledBackChart_nonempty (i : ToricNonemptyPullbackChart K g) :
    Nonempty (toricNonemptyPullbackOpen K g i) := i.property

private abbrev N := (Scheme.Modules.pullback g).obj b.toModule

/-- The line frame inherited from the original maximal-chart frame. -/
def toricPulledBackChartFrame (i : ToricNonemptyPullbackChart K g) :
    SchemeLineFrame (N K g b) (toricNonemptyPullbackOpen K g i) :=
  schemeLineFramePullback g b.toModule (toricMaximalChartOpen K i.val)
    (toricMaximalChartTrivialization K b i.val)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular coefficient of a common pulled-back section is the
pullback of its coefficient in the toric chart. -/
theorem toricPulledBackChartFrame_coefficient (i : ToricNonemptyPullbackChart K g)
    (s : Γ(b.toModule,⊤)) :
    lineFrameGlobalCoefficient (toricPulledBackChartFrame K g b i)
        (schemeGlobalSectionPullback g b.toModule s) =
      g.app (toricMaximalChartOpen K i.val)
        (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i.val) s) :=
  lineFrameGlobalCoefficient_pullback g b.toModule _ _ s

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A section nonvanishing at the image point has unit regular
coefficient in the corresponding local ring on the source scheme. -/
theorem toricPulledBackChartFrame_germ_unit
    (i : ToricNonemptyPullbackChart K g) (y : Y) (hy : y ∈ toricNonemptyPullbackOpen K g i)
    (s : Γ(b.toModule,⊤))
    (hs : (toricScheme K).evaluation (toricMaximalChartOpen K i.val) (g y) hy
      (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i.val) s) ≠ 0) :
    IsUnit (Y.presheaf.germ (toricNonemptyPullbackOpen K g i) y hy
      (lineFrameGlobalCoefficient (toricPulledBackChartFrame K g b i)
        (schemeGlobalSectionPullback g b.toModule s))) := by
  let U := toricMaximalChartOpen K i.val
  let a := lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i.val) s
  have hUnit : IsUnit ((toricScheme K).presheaf.germ U (g y) hy a) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hs
  have hG := ConcreteCategory.congr_hom (g.germ_stalkMap U y hy) a
  rw [toricPulledBackChartFrame_coefficient]
  exact hG ▸ hUnit.map (g.stalkMap y).hom

/-- The nonempty source chart over the chosen chart of the image point. -/
def toricPulledBackPointChart (y : Y) : ToricNonemptyPullbackChart K g :=
  ⟨toricPointChartIndex K (g y),⟨⟨y,toricPointChartIndex_mem K (g y)⟩⟩⟩

theorem toricPulledBackPointChart_mem (y : Y) :
    y ∈ toricNonemptyPullbackOpen K g (toricPulledBackPointChart K g y) :=
  toricPointChartIndex_mem K (g y)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A global toric section nonvanishing at even one image point has
nonzero pullback to the integral source. -/
theorem toricGlobalSectionPullback_ne_zero_of_nonvanishing
    (s : Γ(b.toModule,⊤)) (y : Y)
    (hs : (toricScheme K).evaluation (toricMaximalChartOpen K (toricPointChartIndex K (g y))) (g y)
      (toricPointChartIndex_mem K (g y))
      (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b (toricPointChartIndex K (g y))) s) ≠ 0) :
    schemeGlobalSectionPullback g b.toModule s ≠ 0 := by
  intro h
  let i := toricPulledBackPointChart K g y
  have hUnit := toricPulledBackChartFrame_germ_unit K g b i y
    (toricPulledBackPointChart_mem K g y) s hs
  rw [h,lineFrameGlobalCoefficient_zero,map_zero] at hUnit
  exact not_isUnit_zero hUnit

/-- The effective Cartier equations of a common pulled-back toric
section in its inherited chart frames. -/
def toricPulledBackSectionCartier (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) :
    RationalCartierEquations Y (ToricNonemptyPullbackChart K g) :=
  @framedGlobalSectionCartier Y _ _ _ (toricNonemptyPullbackOpen K g)
    (toricPulledBackChartFrame K g b) (toricNonemptyPullbackOpen_cover K g)
    (fun i => i.property) (schemeGlobalSectionPullback g b.toModule s) hs

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cartier equation in each inherited frame is the generic value
of the pullback of the original chart coefficient. -/
theorem toricPulledBackSectionCartier_equation (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0)
    (i : ToricNonemptyPullbackChart K g) :
    ((toricPulledBackSectionCartier K g b s hs).equation i : Y.functionField) =
      Y.germToFunctionField (toricNonemptyPullbackOpen K g i)
        (g.app (toricMaximalChartOpen K i.val)
          (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i.val) s)) := by
  letI (i : ToricNonemptyPullbackChart K g) : Nonempty (toricNonemptyPullbackOpen K g i) := i.property
  change ((framedGlobalSectionCartier _ (toricPulledBackChartFrame K g b)
    (toricNonemptyPullbackOpen_cover K g) (schemeGlobalSectionPullback g b.toModule s) hs).equation i :
      Y.functionField) = _
  rw [framedGlobalSectionCartier_equation_eq_coefficient,toricPulledBackChartFrame_coefficient]

variable [IsNoetherian Y]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a point where the original section is nonvanishing, the
associated effective Cartier cycle has coefficient zero. -/
theorem toricPulledBackSectionCartier_zero_of_nonvanishing (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) (y : Y)
    (h : (toricScheme K).evaluation (toricMaximalChartOpen K (toricPointChartIndex K (g y))) (g y)
      (toricPointChartIndex_mem K (g y))
      (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b (toricPointChartIndex K (g y))) s) ≠ 0) :
    (toricPulledBackSectionCartier K g b s hs).toCycle y = 0 := by
  let i := toricPulledBackPointChart K g y
  let hy := toricPulledBackPointChart_mem K g y
  let U := toricNonemptyPullbackOpen K g i
  let a := g.app (toricMaximalChartOpen K i.val)
    (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b i.val) s)
  letI : Nonempty U := i.property
  have hUnit := toricPulledBackChartFrame_germ_unit K g b i y hy s h
  rw [toricPulledBackChartFrame_coefficient] at hUnit
  rw [RationalCartierEquations.toCycle_apply _ (i := i) hy,toricPulledBackSectionCartier_equation,
    ← Y.algebraMap_germ_eq_germToFunctionField hy a]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit hUnit

variable [CharZero K] [IsAlgClosed K]
variable (f : Y ⟶ Spec (CommRingCat.of K)) [IsProper f] (hDim : ∀ y : Y, coheight y ≤ 1)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic curve degree is the degree of this common section
divisor whenever the pullback section on the curve is nonzero. -/
theorem toricNefCurvePullbackDegree_common_section
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)
    (s : Γ(b.toModule,⊤)) (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) :
    toricNefCurvePullbackDegree K g f hDim b hb =
      AlgebraicCycle.degree f (toricPulledBackSectionCartier K g b s hs).toCycle := by
  letI (i : ToricNonemptyPullbackChart K g) : Nonempty (toricNonemptyPullbackOpen K g i) := i.property
  rw [toricNefCurvePullbackDegree_eq K g f hDim b hb _ hs]
  have hD := framedGlobalSectionCartier_toWeilDivisor_eq_of_cover
    (toricNonemptyPullbackOpen K g) (toricPullbackLineFrame K g b hb) (toricNonemptyPullbackOpen_cover K g)
    (toricNonemptyPullbackOpen K g) (toricPulledBackChartFrame K g b) (toricNonemptyPullbackOpen_cover K g)
    (schemeGlobalSectionPullback g b.toModule s) hs
  change (toricPullbackSectionCartier K g b hb _ hs).toWeilDivisor =
    (toricPulledBackSectionCartier K g b s hs).toWeilDivisor at hD
  have hCycle := congrArg Subtype.val hD
  change (toricPullbackSectionCartier K g b hb _ hs).toCycle =
    (toricPulledBackSectionCartier K g b s hs).toCycle at hCycle
  rw [hCycle]

end

end Uniruledness.AbelianCover
