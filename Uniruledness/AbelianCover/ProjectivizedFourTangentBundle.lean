import Uniruledness.AbelianCover.RealProjectiveBundleCore
import Uniruledness.AbelianCover.ProjectiveTangentHalfSpaceModel
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Uniruledness.AbelianCover.ProjectiveBundleBlockJacobian
import Uniruledness.AbelianCover.PositiveJacobianAtlas

/-!
# The actual projectivized tangent bundle of a smooth four-manifold with boundary
-/

namespace Uniruledness.AbelianCover

open Bundle Set Filter Function Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E7 := EuclideanSpace ℝ (Fin 7)
private abbrev H4 := EuclideanHalfSpace 4
private abbrev H7 := EuclideanHalfSpace 7
private abbrev V := Fin 4 → ℝ
private abbrev U := Fin 3 → ℝ
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev I4 := 𝓡∂ 4
private abbrev I7 := 𝓡∂ 7

local instance projectivizedTangentFiberT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) :=
  complexProjectivization_t2Space (Fin 4)
local instance projectivizedTangentFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

variable (M : Type) [TopologicalSpace M] [ChartedSpace H4 M] [IsManifold I4 ∞ M]

private abbrev Index := ↥(atlas H4 M)
private abbrev vectorCore := tangentBundleCore I4 M

/-- The real projective bundle core associated to the actual tangent
transition maps of the original smooth four-manifold. -/
def projectivizedFourTangentCore : FiberBundleCore (Index M) M P :=
  realProjectiveBundleCore (vectorCore M) (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))

/-- The actual projectivized tangent bundle, with fiber RP³. -/
abbrev ProjectivizedFourTangentBundle := (projectivizedFourTangentCore M).TotalSpace

instance projectivizedFourTangentBundleTopology : TopologicalSpace (ProjectivizedFourTangentBundle M) :=
  (projectivizedFourTangentCore M).toTopologicalSpace

/-- When the original four-manifold is compact Hausdorff, so is its
actual projectivized tangent bundle. -/
theorem projectivizedFourTangentBundle_compactHausdorff [CompactSpace M] [T2Space M] :
    CompactSpace (ProjectivizedFourTangentBundle M) ∧ T2Space (ProjectivizedFourTangentBundle M) :=
  ⟨fiberBundleCore_compactTotalSpace (projectivizedFourTangentCore M),
    fiberBundleCore_t2TotalSpace (projectivizedFourTangentCore M)⟩

private abbrev Z := projectivizedFourTangentCore M
private abbrev W := ProjectivizedFourTangentBundle M

/-- The ordinary tangent transition, conjugated into the homogeneous
coordinate model of real projective space. -/
def projectivizedFourTangentLinearTransition (i j : Index M) (x : M) : V →L[ℝ] V :=
  projectiveBundleLinearTransition (vectorCore M)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)) i j x

theorem projectivizedFourTangentLinearTransition_contMDiffOn (i j : Index M) :
    ContMDiffOn I4 𝓘(ℝ, V →L[ℝ] V) ∞ (projectivizedFourTangentLinearTransition M i j)
      (i.val.source ∩ j.val.source) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  letI : IsManifold I4 (∞ + 1) M := by simpa using (inferInstance : IsManifold I4 ∞ M)
  letI : (vectorCore M).IsContMDiff I4 ∞ := tangentBundleCore.isContMDiff
  have h := (vectorCore M).contMDiffOn_coordChange (n := ∞) I4 i j
  exact contMDiffOn_const.clm_comp (h.clm_comp contMDiffOn_const)

theorem projectivizedFourTangentLinearTransition_injective (i j : Index M) (x : M)
    (hx : x ∈ i.val.source ∩ j.val.source) :
    Injective (projectivizedFourTangentLinearTransition M i j x) :=
  projectiveBundleLinearTransition_injective (vectorCore M)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)) i j x hx

/-- In a pair of actual base trivializations, the fiber change is
precisely the projective action of the corresponding tangent transition. -/
theorem projectivizedFourTangent_trivialization_change (i j : Index M) (p : W M)
    (hp : p.proj ∈ i.val.source ∩ j.val.source) :
    ((Z M).localTriv j p).2 =
      realProjectiveLinearAction (projectivizedFourTangentLinearTransition M i j p.proj)
        (projectivizedFourTangentLinearTransition_injective M i j p.proj hp)
        ((Z M).localTriv i p).2 := by
  have h := (Z M).coordChange_comp ((Z M).indexAt p.proj) i j p.proj
    ⟨⟨(Z M).mem_baseSet_at p.proj, hp.1⟩, hp.2⟩ p.snd
  have hChange : ((Z M).localTriv j p).2 = (Z M).coordChange i j p.proj ((Z M).localTriv i p).2 := h.symm
  rw [hChange]
  exact projectiveBundleTransition_apply (vectorCore M)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)) i j p.proj hp _

/-- Actual local charts consist of a base half-space chart and an
ordinary affine projective chart in its tangent trivialization. -/
def projectivizedFourTangentChart (i : Index M) (d : Fin 4) :
    OpenPartialHomeomorph (W M) H7 :=
  (((Z M).localTriv i).toOpenPartialHomeomorph.trans
    (i.val.prod (realProjectiveThreeChart d))).trans
      projectiveTangentHalfModelHomeomorph.toOpenPartialHomeomorph

theorem projectivizedFourTangentChart_source_iff (i : Index M) (d : Fin 4) (p : W M) :
    p ∈ (projectivizedFourTangentChart M i d).source ↔
      p.proj ∈ i.val.source ∧ ((Z M).localTriv i p).2 ∈ (realProjectiveThreeChart d).source := by
  change ((p.proj ∈ i.val.source ∧ (p.proj ∈ i.val.source ∧
    ((Z M).localTriv i p).2 ∈ (realProjectiveThreeChart d).source)) ∧ True) ↔ _
  tauto

theorem projectivizedFourTangentChart_model_apply (i : Index M) (d : Fin 4) (p : W M) :
    I7 (projectivizedFourTangentChart M i d p) =
      projectiveTangentHalfModelLinearEquiv (I4 (i.val p.proj), realProjectiveThreeChart d ((Z M).localTriv i p).2) :=
  rfl

theorem projectivizedFourTangentChart_cover (p : W M) :
    ∃ (i : Index M) (d : Fin 4), p ∈ (projectivizedFourTangentChart M i d).source := by
  let i : Index M := ⟨chartAt H4 p.proj, chart_mem_atlas H4 p.proj⟩
  obtain ⟨d, hd⟩ := realProjectiveThreeChart_cover ((Z M).localTriv i p).2
  exact ⟨i, d, (projectivizedFourTangentChart_source_iff M i d p).mpr ⟨mem_chart_source _ _, hd⟩⟩

/-- The projectivized tangent bundle has the actual natural
seven-dimensional half-space atlas. -/
@[instance_reducible]
def projectivizedFourTangentChartedSpace : ChartedSpace H7 (W M) where
  atlas := range (fun p : Index M × Fin 4 => projectivizedFourTangentChart M p.1 p.2)
  chartAt p := projectivizedFourTangentChart M (projectivizedFourTangentChart_cover M p).choose
    (projectivizedFourTangentChart_cover M p).choose_spec.choose
  mem_chart_source p := (projectivizedFourTangentChart_cover M p).choose_spec.choose_spec
  chart_mem_atlas p := mem_range_self ((projectivizedFourTangentChart_cover M p).choose,
    (projectivizedFourTangentChart_cover M p).choose_spec.choose)


set_option maxHeartbeats 22000000 in
/-- The actual projectivized tangent coordinate transitions are smooth.
Their base part is the original smooth chart transition and their
fiber part is the normalized projective action of its tangent map. -/
theorem projectivizedFourTangentChart_transition_point
    (i j : Index M) (d e : Fin 4) (w : E7)
    (hw : w ∈ I7.symm ⁻¹' ((projectivizedFourTangentChart M i d).symm.trans
        (projectivizedFourTangentChart M j e)).source ∩ range I7) :
    ContDiffWithinAt ℝ ∞ (I7 ∘ (projectivizedFourTangentChart M i d).symm.trans
      (projectivizedFourTangentChart M j e) ∘ I7.symm)
      (I7.symm ⁻¹' ((projectivizedFourTangentChart M i d).symm.trans
        (projectivizedFourTangentChart M j e)).source ∩ range I7) w ∧
    0 < (fderivWithin ℝ (I7 ∘ (projectivizedFourTangentChart M i d).symm.trans
      (projectivizedFourTangentChart M j e) ∘ I7.symm) (range I7) w).toLinearMap.det := by
  let c := projectivizedFourTangentChart M i d
  let c' := projectivizedFourTangentChart M j e
  let S := I7.symm ⁻¹' (c.symm.trans c').source ∩ range I7
  let L := projectiveTangentHalfModelLinearEquiv
  let a (v : E7) := (L.symm v).1
  let b (v : E7) := (L.symm v).2
  let base (v : E7) := i.val.symm (I4.symm (a v))
  let A (v : E7) := projectivizedFourTangentLinearTransition M i j (base v)
  let C (v : E7) := I4 (j.val (base v))
  let F (v : E7) := L (C v, realProjectiveThreeActionCoordinates d e (A v) (b v))
  have hCoords (v : E7) (hv : v ∈ S) :
      let p := c.symm (I7.symm v)
      a v = I4 (i.val p.proj) ∧
      b v = realProjectiveThreeChart d ((Z M).localTriv i p).2 := by
    let p := c.symm (I7.symm v)
    have h : I7 (c p) = v := by
      change I7 (c (c.symm (I7.symm v))) = v
      rw [c.right_inv hv.1.1, I7.right_inv hv.2]
    have h' := congrArg L.symm h
    rw [show I7 (c p) = L (I4 (i.val p.proj), realProjectiveThreeChart d ((Z M).localTriv i p).2) from
      projectivizedFourTangentChart_model_apply M i d p, L.symm_apply_apply] at h'
    exact ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩
  have hData (v : E7) (hv : v ∈ S) :
      let p := c.symm (I7.symm v)
      p.proj ∈ i.val.source ∩ j.val.source ∧ base v = p.proj ∧
      (realProjectiveThreeChart d).symm (b v) = ((Z M).localTriv i p).2 ∧
      ((Z M).localTriv j p).2 ∈ (realProjectiveThreeChart e).source := by
    let p := c.symm (I7.symm v)
    have hCi := (projectivizedFourTangentChart_source_iff M i d p).mp (c.map_target hv.1.1)
    have hCj := (projectivizedFourTangentChart_source_iff M j e p).mp hv.1.2
    have h := hCoords v hv
    refine ⟨⟨hCi.1, hCj.1⟩, ?_, ?_, hCj.2⟩
    · change i.val.symm (I4.symm (a v)) = p.proj
      rw [h.1, I4.left_inv, i.val.left_inv hCi.1]
    · rw [h.2, (realProjectiveThreeChart d).left_inv hCi.2]

  have hPivot (v : E7) (hv : v ∈ S) : A v (realProjectiveThreeLift d (b v)) e ≠ 0 := by
    let p := c.symm (I7.symm v)
    obtain ⟨hp, hBase, hb, he⟩ := hData v hv
    have hT := projectivizedFourTangent_trivialization_change M i j p hp
    have hNZ : Injective (A v) := by
      change Injective (projectivizedFourTangentLinearTransition M i j (base v))
      rw [hBase]
      exact projectivizedFourTangentLinearTransition_injective M i j p.proj hp
    apply (realProjectiveThreeAction_mem_chart_iff d e (A v) hNZ (b v)).mp
    rw [hb]
    have hEq : realProjectiveLinearAction (A v) hNZ ((Z M).localTriv i p).2 =
        ((Z M).localTriv j p).2 := by
      obtain ⟨z, hz, hRep⟩ := realProjectivePoint_exists_rep (((Z M).localTriv i p).2)
      rw [← hRep, realProjectiveLinearAction_rep]
      rw [hT, ← hRep, realProjectiveLinearAction_rep]
      apply (realProjectivePoint_eq_iff _ _ _ _).mpr
      refine ⟨1, ?_⟩
      rw [one_smul]
      change projectivizedFourTangentLinearTransition M i j p.proj z = A v z
      change projectivizedFourTangentLinearTransition M i j p.proj z =
        projectivizedFourTangentLinearTransition M i j (base v) z
      rw [hBase]
    rw [hEq]
    exact he
  have hEq (v : E7) (hv : v ∈ S) :
      (I7 ∘ (c.symm.trans c') ∘ I7.symm) v = F v := by
    let p := c.symm (I7.symm v)
    obtain ⟨hp, hBase, hb, he⟩ := hData v hv
    have hNZ : Injective (A v) := by
      change Injective (projectivizedFourTangentLinearTransition M i j (base v))
      rw [hBase]
      exact projectivizedFourTangentLinearTransition_injective M i j p.proj hp
    have hT := projectivizedFourTangent_trivialization_change M i j p hp
    have hEqFiber : realProjectiveLinearAction (A v) hNZ ((realProjectiveThreeChart d).symm (b v)) =
        ((Z M).localTriv j p).2 := by
      rw [hb]
      obtain ⟨z, hz, hRep⟩ := realProjectivePoint_exists_rep (((Z M).localTriv i p).2)
      rw [← hRep, realProjectiveLinearAction_rep]
      rw [hT, ← hRep, realProjectiveLinearAction_rep]
      apply (realProjectivePoint_eq_iff _ _ _ _).mpr
      refine ⟨1, ?_⟩
      rw [one_smul]
      change projectivizedFourTangentLinearTransition M i j p.proj z =
        projectivizedFourTangentLinearTransition M i j (base v) z
      rw [hBase]
    have hFiberCoord := realProjectiveThreeAction_chart_apply d e (A v) hNZ (b v) (hPivot v hv)
    rw [hEqFiber] at hFiberCoord
    change I7 (c' p) = F v
    rw [projectivizedFourTangentChart_model_apply]
    change L (I4 (j.val p.proj), realProjectiveThreeChart e ((Z M).localTriv j p).2) = _
    rw [hFiberCoord]
    change L (I4 (j.val p.proj), _) = L (I4 (j.val (base v)), _)
    rw [hBase]
  have hMap : MapsTo a (range I7) (range I4) := by
    intro v hv
    have h := projectiveTangentHalfModelHomeomorph_inverse_coordinates v hv
    change (projectiveTangentHalfModelLinearEquiv.symm v).1 ∈ range I4
    rw [← congrArg Prod.fst h]
    exact mem_range_self _
  have hwS : w ∈ S := hw
  let p := c.symm (I7.symm w)
  obtain ⟨hp, hBase, hb, he⟩ := hData w hwS
  have hW : a w = I4 (i.val p.proj) := (hCoords w hwS).1
  have hiA : i.val ∈ IsManifold.maximalAtlas I4 ∞ M := (contDiffGroupoid ∞ I4).subset_maximalAtlas i.property
  have hjA : j.val ∈ IsManifold.maximalAtlas I4 ∞ M := (contDiffGroupoid ∞ I4).subset_maximalAtlas j.property
  have hBaseAt : ContMDiffAt I4 I4 ∞ j.val p.proj :=
    (contMDiffOn_of_mem_maximalAtlas hjA p.proj hp.2).contMDiffAt (j.val.open_source.mem_nhds hp.2)
  have hDiff := ((contMDiffAt_iff_of_mem_maximalAtlas hiA (IsManifold.chart_mem_maximalAtlas (j.val p.proj))
    hp.1 (mem_chart_source H4 (j.val p.proj))).mp hBaseAt).2
  have hBaseDiff : ContDiffWithinAt ℝ ∞ (fun u : E4 => I4 (j.val (i.val.symm (I4.symm u)))) (range I4) (a w) := by
    rw [hW]
    exact hDiff
  have hAAt : ContMDiffAt I4 𝓘(ℝ, V →L[ℝ] V) ∞
      (projectivizedFourTangentLinearTransition M i j) p.proj :=
    (projectivizedFourTangentLinearTransition_contMDiffOn M i j p.proj hp).contMDiffAt
      ((i.val.open_source.inter j.val.open_source).mem_nhds hp)
  have hDiffA := ((contMDiffAt_iff_of_mem_maximalAtlas hiA
    (IsManifold.chart_mem_maximalAtlas (projectivizedFourTangentLinearTransition M i j p.proj))
    hp.1 (mem_chart_source (V →L[ℝ] V) _)).mp hAAt).2
  have hADiff : ContDiffWithinAt ℝ ∞
      (fun u : E4 => projectivizedFourTangentLinearTransition M i j (i.val.symm (I4.symm u)))
      (range I4) (a w) := by
    rw [hW]
    exact hDiffA
  have ha : ContDiff ℝ ∞ a := contDiff_fst.comp L.symm.contDiff
  have hb' : ContDiff ℝ ∞ b := contDiff_snd.comp L.symm.contDiff
  have hC : ContDiffWithinAt ℝ ∞ C (range I7) w :=
    hBaseDiff.comp w ha.contDiffAt.contDiffWithinAt hMap
  have hA : ContDiffWithinAt ℝ ∞ A (range I7) w :=
    hADiff.comp w ha.contDiffAt.contDiffWithinAt hMap
  let Q (p : (V →L[ℝ] V) × U) := realProjectiveThreeActionCoordinates d e p.1 p.2
  have hQ : ContDiffAt ℝ ∞ Q (A w, b w) :=
    realProjectiveThreeActionCoordinates_contDiffAt d e (A w) (b w) (hPivot w hwS)
  have hAB : ContDiffWithinAt ℝ ∞ (fun v : E7 => (A v, b v)) (range I7) w :=
    hA.prodMk hb'.contDiffAt.contDiffWithinAt
  have hFiberDiff : ContDiffWithinAt ℝ ∞ (Q ∘ fun v : E7 => (A v, b v)) (range I7) w :=
    hQ.comp_contDiffWithinAt w hAB
  have hF : ContDiffWithinAt ℝ ∞ F (range I7) w :=
    L.contDiff.comp_contDiffWithinAt (hC.prodMk hFiberDiff)

  refine ⟨(hF.mono inter_subset_right).congr (fun v hv => hEq v hv) (hEq w hwS), ?_⟩
  have hNear : ∀ᶠ v in 𝓝[range I7] w, v ∈ S := by
    have hOpen := (c.symm.trans c').open_source.eventually_mem hwS.1
    have hT : ∀ᶠ v in 𝓝[range I7] w, I7.symm v ∈ (c.symm.trans c').source :=
      I7.continuous_symm.continuousAt.eventually hOpen |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [hT, self_mem_nhdsWithin] with v hv hr
    exact ⟨hv, hr⟩
  have hGerm : (I7 ∘ (c.symm.trans c') ∘ I7.symm) =ᶠ[𝓝[range I7] w] F :=
    hNear.mono (fun v hv => hEq v hv)
  rw [hGerm.fderivWithin_eq (hEq w hwS)]
  let G (u : E4) := I4 (j.val (i.val.symm (I4.symm u)))
  let T (u : E4) := projectivizedFourTangentLinearTransition M i j (i.val.symm (I4.symm u))
  let J (p : E4 × U) := realProjectiveThreeActionCoordinates d e (T p.1) p.2
  let Ψ (p : E4 × U) := (G p.1, J p)
  let D := range I4 ×ˢ (univ : Set U)
  let u := a w
  let z := b w
  have hMapL : MapsTo L.symm (range I7) D := fun v hv => ⟨hMap hv, mem_univ _⟩
  have hFst : MapsTo (Prod.fst : E4 × U → E4) D (range I4) := fun v hv => hv.1
  have hGprod : ContDiffWithinAt ℝ ∞ (G ∘ Prod.fst) D (u, z) :=
    hBaseDiff.comp (u, z) contDiff_fst.contDiffAt.contDiffWithinAt hFst
  have hTprod : ContDiffWithinAt ℝ ∞ (T ∘ Prod.fst) D (u, z) :=
    hADiff.comp (u, z) contDiff_fst.contDiffAt.contDiffWithinAt hFst
  have hPair : ContDiffWithinAt ℝ ∞ (fun v : E4 × U => (T v.1, v.2)) D (u, z) :=
    hTprod.prodMk contDiff_snd.contDiffAt.contDiffWithinAt
  have hQt : ContDiffAt ℝ ∞ Q (T u, z) := hQ
  have hJ : ContDiffWithinAt ℝ ∞ J D (u, z) := by
    change ContDiffWithinAt ℝ ∞ (Q ∘ fun v : E4 × U => (T v.1, v.2)) D (u, z)
    exact hQt.comp_contDiffWithinAt (u, z) hPair
  have hΨ : ContDiffWithinAt ℝ ∞ Ψ D (L.symm w) := hGprod.prodMk hJ
  let DΨ := fderivWithin ℝ Ψ D (L.symm w)
  have hΨDer : HasFDerivWithinAt Ψ DΨ D (L.symm w) :=
    (hΨ.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hChain : HasFDerivWithinAt F (L.toContinuousLinearMap.comp (DΨ.comp L.symm.toContinuousLinearMap))
      (range I7) w :=
    (L.hasFDerivAt.hasFDerivWithinAt.comp w
      (hΨDer.comp w L.symm.hasFDerivAt.hasFDerivWithinAt hMapL) (mapsTo_univ _ _))
  rw [hChain.fderivWithin (I7.uniqueDiffOn w hwS.2)]
  change 0 < (L.toLinearMap.comp (DΨ.toLinearMap.comp L.symm.toLinearMap)).det
  have hDet := LinearMap.det_conj DΨ.toLinearMap L.toLinearEquiv
  change (L.toLinearMap.comp (DΨ.toLinearMap.comp L.symm.toLinearMap)).det = DΨ.toLinearMap.det at hDet
  rw [hDet]
  have hu : u ∈ range I4 := hMap hwS.2
  have hJac := projectiveBundleBlockJacobian G J (range I4) u z I4.uniqueDiffOn hu hBaseDiff hJ
  change 0 < DΨ.toLinearMap.det
  rw [show DΨ.toLinearMap.det = (fderivWithin ℝ G (range I4) u).toLinearMap.det *
      (fderiv ℝ (fun v => J (u, v)) z).toLinearMap.det from hJac]
  have hDbase : (fderivWithin ℝ G (range I4) u) = (vectorCore M).coordChange i j p.proj := by
    change fderivWithin ℝ G (range I4) (a w) = _
    rw [hW, tangentBundleCore_coordChange]
    rfl
  have hLinear : T u = projectivizedFourTangentLinearTransition M i j p.proj := by
    change projectivizedFourTangentLinearTransition M i j (base w) = _
    rw [hBase]
  have hDetT : (T u).toLinearMap.det = (fderivWithin ℝ G (range I4) u).toLinearMap.det := by
    rw [hLinear, hDbase]
    let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
    change (Q.toLinearMap.comp (((vectorCore M).coordChange i j p.proj).toLinearMap.comp
      Q.symm.toLinearMap)).det = _
    exact LinearMap.det_conj _ Q.toLinearEquiv
  have hTinj : Injective (T u) := hLinear.symm ▸ projectivizedFourTangentLinearTransition_injective M i j p.proj hp
  have hTnz : (T u).toLinearMap.det ≠ 0 :=
    (LinearEquiv.ofBijective (T u).toLinearMap ⟨hTinj, LinearMap.surjective_of_injective hTinj⟩).isUnit_det'.ne_zero
  have hPivotNZ : T u (realProjectiveThreeLift d z) e ≠ 0 := hPivot w hwS
  have hFiberJac := realProjectiveThreeActionCoordinates_jacobian d e (T u) z hPivotNZ
  have hFiberNZ : (fderiv ℝ (realProjectiveThreeActionCoordinates d e (T u)) z).toLinearMap.det ≠ 0 := by
    intro hZero
    rw [hZero, mul_zero] at hFiberJac
    exact hTnz hFiberJac
  have hPivotPos : 0 < (T u (realProjectiveThreeLift d z) e) ^ 4 := by
    rw [show (T u (realProjectiveThreeLift d z) e) ^ 4 = ((T u (realProjectiveThreeLift d z) e) ^ 2) ^ 2 from by ring]
    exact pow_pos (sq_pos_of_ne_zero hPivotNZ) 2
  rw [← hDetT, hFiberJac]
  change 0 < ((T u (realProjectiveThreeLift d z) e) ^ 4 *
    (fderiv ℝ (realProjectiveThreeActionCoordinates d e (T u)) z).toLinearMap.det) *
    (fderiv ℝ (realProjectiveThreeActionCoordinates d e (T u)) z).toLinearMap.det
  rw [mul_assoc, ← pow_two]
  exact mul_pos hPivotPos (sq_pos_of_ne_zero hFiberNZ)

/-- Smoothness of the natural projectivized tangent atlas. -/
theorem projectivizedFourTangentChart_transition_contDiffOn
    (i j : Index M) (d e : Fin 4) :
    ContDiffOn ℝ ∞ (I7 ∘ (projectivizedFourTangentChart M i d).symm.trans
      (projectivizedFourTangentChart M j e) ∘ I7.symm)
      (I7.symm ⁻¹' ((projectivizedFourTangentChart M i d).symm.trans
        (projectivizedFourTangentChart M j e)).source ∩ range I7) :=
  fun w hw => (projectivizedFourTangentChart_transition_point M i j d e w hw).1

/-- The canonical projectivized tangent atlas is positively oriented,
even without an orientation of its base. -/
theorem projectivizedFourTangent_positiveJacobianAtlas :
    letI := projectivizedFourTangentChartedSpace M
    PositiveJacobianAtlas I7 (W M) := by
  letI := projectivizedFourTangentChartedSpace M
  rintro c ⟨⟨i, a⟩, rfl⟩ d ⟨⟨j, b⟩, rfl⟩ w hw
  exact (projectivizedFourTangentChart_transition_point M i j a b w hw).2

/-- The actual projectivized tangent bundle of a smooth four-manifold is
a genuine smooth seven-dimensional manifold with boundary. -/
theorem projectivizedFourTangent_isManifold :
    letI := projectivizedFourTangentChartedSpace M
    IsManifold I7 ∞ (W M) := by
  letI := projectivizedFourTangentChartedSpace M
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨⟨i, a⟩, rfl⟩ := hc
  obtain ⟨⟨j, b⟩, rfl⟩ := hd
  exact projectivizedFourTangentChart_transition_contDiffOn M i j a b


private theorem halfModel_interiorChart_iff {n : ℕ} [NeZero n] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace n) Y] [IsManifold (𝓡∂ n) ∞ Y]
    (c : OpenPartialHomeomorph Y (EuclideanHalfSpace n)) (y : Y)
    (hc : c ∈ atlas (EuclideanHalfSpace n) Y) (hy : y ∈ c.source) :
    (𝓡∂ n).IsInteriorPoint y ↔ 0 < (c y).val 0 := by
  let I := 𝓡∂ n
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hy]
  have h : c.extend I y ∈ interior (c.extend I).target ↔ c.extend I y ∈ interior (range I) :=
    ⟨fun hz => c.interior_extend_target_subset_interior_range (I := I) hz,
      c.mem_interior_extend_target (c.map_source hy)⟩
  rw [h, interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The boundary of the projectivized tangent bundle lies precisely over
the boundary of its four-dimensional base. -/
theorem projectivizedFourTangent_isBoundaryPoint_iff (p : W M) :
    letI := projectivizedFourTangentChartedSpace M
    I7.IsBoundaryPoint p ↔ I4.IsBoundaryPoint p.proj := by
  letI := projectivizedFourTangentChartedSpace M
  letI := projectivizedFourTangent_isManifold M
  obtain ⟨i, d, hp⟩ := projectivizedFourTangentChart_cover M p
  let c := projectivizedFourTangentChart M i d
  have hc : c ∈ atlas H7 (W M) := mem_range_self (i, d)
  have hi := (projectivizedFourTangentChart_source_iff M i d p).mp hp |>.1
  rw [I7.isBoundaryPoint_iff_not_isInteriorPoint, I4.isBoundaryPoint_iff_not_isInteriorPoint,
    halfModel_interiorChart_iff c p hc hp, halfModel_interiorChart_iff i.val p.proj i.property hi]
  change (¬0 < (I7 (c p)) 0) ↔ ¬0 < (I4 (i.val p.proj)) 0
  rw [projectivizedFourTangentChart_model_apply, projectiveTangentHalfModelLinearEquiv_first]

end

end Uniruledness.AbelianCover
