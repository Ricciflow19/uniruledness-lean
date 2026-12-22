import Uniruledness.AbelianCover.NormalizationRealFixedProjectiveCollarTransition
import Uniruledness.AbelianCover.NormalizationRealNormalProjectiveManifold

/-!
# The actual fiberwise parametrization of the projectivized tangent collar
-/

namespace Uniruledness.AbelianCover

open Bundle Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev W := NormalizationRealFixedFilling
private abbrev U := Fin 3 → ℝ
private abbrev H := EuclideanHalfSpace (3+1)
private abbrev I := 𝓡∂ (3+1)
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Y := NormalizationRealCollaredProjectiveTangent
private abbrev T := normalizationRealFixedFillingCollarInterval
private abbrev L := realHalfSpaceConsLinearEquiv 3
private abbrev fc (p : F) := (normalizationRealReflectionChart p).fixedChart
private abbrev idx := normalizationRealFixedProjectiveCollarIndex
private abbrev base := normalizationRealFixedFillingCollarBase

local instance projectiveCollarMapAmbientCharts : ChartedSpace H W := normalizationRealFixedFillingExpandedChartedSpace
local instance projectiveCollarMapAmbientSmooth : IsManifold I ∞ W := normalizationRealFixedFillingExpanded_isManifold

private abbrev Z := normalizationRealNormalProjectiveCore
private abbrev C := projectivizedFourTangentCore W

/-- The normal projective direction is retained in a marked collar
tangent chart over the corresponding inward base point. -/
def normalizationRealFixedProjectiveCollarMap (p : N × T) : Y :=
  (C.localTriv (idx p.1.proj)).toOpenPartialHomeomorph.symm
    (base (p.1.proj,p.2),(Z.localTriv p.1.proj p.1).2)

private theorem base_mem (p : F) (z : F × T) (hz : z.1 ∈ (fc p).source) :
    base z ∈ (idx p).val.source :=
  (normalizationRealFixedFillingCollarChart_source p (base z)).mpr ⟨z.1,z.2,hz,rfl⟩

private theorem own_base_mem (z : N × T) :
    base (z.1.proj,z.2) ∈ (idx z.1.proj).val.source :=
  base_mem z.1.proj (z.1.proj,z.2) (normalizationRealReflectionChart z.1.proj).fixedChart_center_mem

/-- The parametrization has exactly the original collar base point
and the same homogeneous projective direction in its own trivialization. -/
theorem normalizationRealFixedProjectiveCollarMap_data (p : N × T) :
    (normalizationRealFixedProjectiveCollarMap p).proj = base (p.1.proj,p.2) ∧
      (C.localTriv (idx p.1.proj) (normalizationRealFixedProjectiveCollarMap p)).2 =
        (Z.localTriv p.1.proj p.1).2 := by
  let e := (C.localTriv (idx p.1.proj)).toOpenPartialHomeomorph
  let v := (base (p.1.proj,p.2),(Z.localTriv p.1.proj p.1).2)
  have hv : v ∈ e.target := ⟨own_base_mem p,mem_univ _⟩
  have h := e.right_inv hv
  have hProj := (C.localTriv (idx p.1.proj)).proj_toFun _ (e.map_target hv)
  exact ⟨hProj.symm.trans (congrArg Prod.fst h),congrArg Prod.snd h⟩

/-- The parametrization retains the projective fiber coordinates in
every overlapping adapted collar trivialization. -/
theorem normalizationRealFixedProjectiveCollarMap_trivialization (p : N × T) (q : F)
    (hq : p.1.proj ∈ (fc q).source) :
    (C.localTriv (idx q) (normalizationRealFixedProjectiveCollarMap p)).2 = (Z.localTriv q p.1).2 := by
  let x := p.1.proj
  let y := normalizationRealFixedProjectiveCollarMap p
  obtain ⟨hBase,hFiber⟩ := normalizationRealFixedProjectiveCollarMap_data p
  have hx : x ∈ (fc x).source := (normalizationRealReflectionChart x).fixedChart_center_mem
  have hxy : y.proj ∈ (idx x).val.source ∩ (idx q).val.source := by
    change (normalizationRealFixedProjectiveCollarMap p).proj ∈ _
    rw [hBase]
    exact ⟨base_mem x (x,p.2) hx,base_mem q (x,p.2) hq⟩
  have hT := projectivizedFourTangent_trivialization_change W (idx x) (idx q) y hxy
  have hN := normalizationRealNormalProjective_trivialization_change x q p.1 ⟨hx,hq⟩
  have hLin : projectivizedFourTangentLinearTransition W (idx x) (idx q) y.proj =
      normalizationRealNormalLinearTransition x q x := by
    change projectivizedFourTangentLinearTransition W (idx x) (idx q) (normalizationRealFixedProjectiveCollarMap p).proj = _
    rw [hBase]
    exact normalizationRealFixedProjectiveCollar_linearTransition x q x p.2 ⟨hx,hq⟩
  rw [hT,hN]
  change realProjectiveLinearAction _ _ (C.localTriv (idx x) y).2 =
    realProjectiveLinearAction _ _ (Z.localTriv x p.1).2
  rw [show (C.localTriv (idx x) y).2 = (Z.localTriv x p.1).2 from hFiber]
  generalize hP : (Z.localTriv x p.1).2 = v
  obtain ⟨u,hu,rfl⟩ := realProjectivePoint_exists_rep v
  rw [realProjectiveLinearAction_rep,realProjectiveLinearAction_rep]
  exact (realProjectivePoint_eq_iff _ _ _ _).mpr ⟨1,by rw [one_smul,hLin]⟩

/-- Distinct normal projective directions or distinct collar times give
distinct points of the projectivized tangent bundle. -/
theorem normalizationRealFixedProjectiveCollarMap_injective :
    Injective normalizationRealFixedProjectiveCollarMap := by
  intro p q he
  have h₁ := (normalizationRealFixedProjectiveCollarMap_data p).1
  have h₂ := (normalizationRealFixedProjectiveCollarMap_data q).1
  have hB : (p.1.proj,p.2) = (q.1.proj,q.2) := normalizationRealFixedFillingCollarBase_injective
    (h₁.symm.trans ((congrArg Bundle.TotalSpace.proj he).trans h₂))
  have hPr : p.1.proj = q.1.proj := congrArg Prod.fst hB
  have hTime : p.2 = q.2 := congrArg (fun z : F × T => z.2) hB
  have hp := (normalizationRealFixedProjectiveCollarMap_data p).2
  have hq := (normalizationRealFixedProjectiveCollarMap_data q).2
  have hEq : (Z.localTriv p.1.proj p.1).2 = (Z.localTriv p.1.proj q.1).2 := by
    rw [← hp,he,hPr,hq]
  let e := (Z.localTriv p.1.proj).toOpenPartialHomeomorph
  have hps : p.1 ∈ e.source := (normalizationRealReflectionChart p.1.proj).fixedChart_center_mem
  have hqs : q.1 ∈ e.source := by
    change q.1.proj ∈ (fc p.1.proj).source
    rw [← hPr]
    exact hps
  have hBase : (e p.1).1 = (e q.1).1 := by
    rw [(Z.localTriv p.1.proj).proj_toFun p.1 hps,(Z.localTriv p.1.proj).proj_toFun q.1 hqs]
    exact hPr
  exact Prod.ext (e.injOn hps hqs (Prod.ext hBase hEq)) hTime

/-- The collar covers every tangent projective point lying over the
marked base collar, including its entire zero face. -/
theorem normalizationRealFixedProjectiveCollarMap_range :
    range normalizationRealFixedProjectiveCollarMap =
      {y : Y | y.proj ∈ range normalizationRealFixedFillingCollarBase} := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(p.1.proj,p.2),(normalizationRealFixedProjectiveCollarMap_data p).1.symm⟩
  · rintro ⟨⟨x,t⟩,hBase⟩
    let e := (C.localTriv (idx x)).toOpenPartialHomeomorph
    let f := (Z.localTriv x).toOpenPartialHomeomorph
    have hx : x ∈ (fc x).source := (normalizationRealReflectionChart x).fixedChart_center_mem
    have hy : y ∈ e.source := by
      change y.proj ∈ (idx x).val.source
      rw [← hBase]
      exact base_mem x (x,t) hx
    let n := f.symm (x,(e y).2)
    have hnf : f n = (x,(e y).2) := f.right_inv ⟨hx,mem_univ _⟩
    have hns : n ∈ f.source := f.map_target ⟨hx,mem_univ _⟩
    have hn : n.proj = x := ((Z.localTriv x).proj_toFun n hns).symm.trans (congrArg Prod.fst hnf)
    refine ⟨(n,t),?_⟩
    unfold normalizationRealFixedProjectiveCollarMap
    change (C.localTriv (idx n.proj)).toOpenPartialHomeomorph.symm (base (n.proj,t),(Z.localTriv n.proj n).2) = y
    rw [hn]
    change e.symm (normalizationRealFixedFillingCollarBase (x,t),(f n).2) = y
    rw [hBase,congrArg Prod.snd hnf]
    change e.symm (y.proj,(e y).2) = y
    have hPair : (y.proj,(e y).2) = e y := Prod.ext
      ((C.localTriv (idx x)).proj_toFun y hy).symm rfl
    rw [hPair,e.left_inv hy]

end

end Uniruledness.AbelianCover
