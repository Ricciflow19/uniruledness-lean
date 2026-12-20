import Uniruledness.AbelianCover.NormalizationFixedRealManifold
import Uniruledness.AbelianCover.ProjectivizedFourTangentBundle

/-!
# Projective normal directions along the real fixed locus

Complex multiplication identifies the imaginary normal derivative of
a reflection chart with the derivative of its real chart. The time
direction is fixed, so the projective normal bundle of the cylinder
reflection is the projectivization of the trivial line plus the real
tangent bundle.
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

set_option maxHeartbeats 16000000
set_option maxRecDepth 3072

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev P := ↥(realProjectivePoints (Fin 4))

local instance realNormalProjectiveFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩
local instance realNormalProjectiveToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) :=
  complexProjectivization_t2Space ToricHomogeneousIndex
local instance realNormalProjectiveComplexT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) :=
  complexProjectivization_t2Space (Fin 4)

local instance realNormalFixedCharts : ChartedSpace U F :=
  normalizationRealFixedChartedSpace
local instance realNormalFixedSmooth : IsManifold (𝓘(ℝ, U)) ∞ F :=
  normalizationRealFixedPoints_isManifold

private def index (p : F) : ↥(atlas U F) :=
  ⟨(normalizationRealReflectionChart p).fixedChart, normalizationRealReflectionChart_fixed_mem_atlas p⟩

/-- The real tangent vector bundle with one additional fixed real
coordinate, in the actual reflection charts. -/
def normalizationRealNormalVectorCore : VectorBundleCore ℝ F (ℝ × U) F := by
  let B := tangentBundleCore (𝓘(ℝ, U)) F
  let T (p q : F) (x : F) := (ContinuousLinearMap.id ℝ ℝ).prodMap (B.coordChange (index p) (index q) x)
  refine
    { baseSet := fun p => (index p).val.source
      isOpen_baseSet := fun p => (index p).val.open_source
      indexAt := id
      mem_baseSet_at := fun p => (normalizationRealReflectionChart p).fixedChart_center_mem
      coordChange := T
      coordChange_self := ?_
      continuousOn_coordChange := ?_
      coordChange_comp := ?_ }
  · intro i x hx v
    change (v.1, B.coordChange (index i) (index i) x v.2) = v
    rw [B.coordChange_self (index i) x hx]
  · intro i j
    exact (ContinuousLinearMap.prodMapL ℝ ℝ ℝ U U).continuous.comp_continuousOn
      (continuousOn_const.prodMk (B.continuousOn_coordChange (index i) (index j)))
  · intro i j k x hx v
    change (v.1, B.coordChange (index j) (index k) x
      (B.coordChange (index i) (index j) x v.2)) = (v.1, B.coordChange (index i) (index k) x v.2)
    rw [B.coordChange_comp (index i) (index j) (index k) x hx]

theorem normalizationRealNormalVectorCore_baseSet (p : F) :
    normalizationRealNormalVectorCore.baseSet p = (normalizationRealReflectionChart p).fixedChart.source :=
  rfl

/-- In a real reflection chart the last three coordinates of its
augmented tangent transition are the actual fixed-chart derivative. -/
theorem normalizationRealNormalVectorCore_coordChange (p q x : F) (w : ℝ × U) :
    normalizationRealNormalVectorCore.coordChange p q x w =
      (w.1, fderiv ℝ (fun y => (normalizationRealReflectionChart q).fixedChart
        ((normalizationRealReflectionChart p).fixedChart.symm y))
        ((normalizationRealReflectionChart p).fixedChart x) w.2) := by
  change (w.1, (tangentBundleCore (𝓘(ℝ, U)) F).coordChange (index p) (index q) x w.2) = _
  rw [tangentBundleCore_coordChange]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- The compact projective normal bundle, with its genuine
projective-bundle topology and actual transition maps. -/
def normalizationRealNormalProjectiveCore : FiberBundleCore F F P :=
  realProjectiveBundleCore normalizationRealNormalVectorCore (realProjectivePivotSplit 0)

abbrev NormalizationRealNormalProjectiveBundle :=
  normalizationRealNormalProjectiveCore.TotalSpace

instance normalizationRealNormalProjectiveBundle_topologicalSpace :
    TopologicalSpace NormalizationRealNormalProjectiveBundle :=
  normalizationRealNormalProjectiveCore.toTopologicalSpace

theorem normalizationRealNormalProjectiveBundle_compactHausdorff :
    CompactSpace NormalizationRealNormalProjectiveBundle ∧ T2Space NormalizationRealNormalProjectiveBundle :=
  ⟨fiberBundleCore_compactTotalSpace normalizationRealNormalProjectiveCore,
    fiberBundleCore_t2TotalSpace normalizationRealNormalProjectiveCore⟩

/-- The homogeneous normal transition is the derivative transition
of the actual fixed tangent bundle, augmented by the time coordinate. -/
def normalizationRealNormalLinearTransition (p q x : F) : V →L[ℝ] V :=
  projectiveBundleLinearTransition normalizationRealNormalVectorCore (realProjectivePivotSplit 0) p q x

theorem normalizationRealNormalLinearTransition_injective (p q x : F)
    (hx : x ∈ (normalizationRealReflectionChart p).fixedChart.source ∩
      (normalizationRealReflectionChart q).fixedChart.source) :
    Injective (normalizationRealNormalLinearTransition p q x) :=
  projectiveBundleLinearTransition_injective normalizationRealNormalVectorCore
    (realProjectivePivotSplit 0) p q x hx

theorem normalizationRealNormalProjective_trivialization_change (p q : F)
    (w : NormalizationRealNormalProjectiveBundle)
    (hw : w.proj ∈ (normalizationRealReflectionChart p).fixedChart.source ∩
      (normalizationRealReflectionChart q).fixedChart.source) :
    ((normalizationRealNormalProjectiveCore.localTriv q) w).2 =
      realProjectiveLinearAction (normalizationRealNormalLinearTransition p q w.proj)
        (normalizationRealNormalLinearTransition_injective p q w.proj hw)
          ((normalizationRealNormalProjectiveCore.localTriv p) w).2 := by
  let Z := normalizationRealNormalProjectiveCore
  have h := Z.coordChange_comp (Z.indexAt w.proj) p q w.proj
    ⟨⟨Z.mem_baseSet_at w.proj, hw.1⟩, hw.2⟩ w.snd
  have hChange : ((Z.localTriv q) w).2 = Z.coordChange p q w.proj ((Z.localTriv p) w).2 := h.symm
  change ((Z.localTriv q) w).2 = _
  rw [hChange]
  exact projectiveBundleTransition_apply normalizationRealNormalVectorCore
    (realProjectivePivotSplit 0) p q w.proj hw _

end

end Uniruledness.AbelianCover
