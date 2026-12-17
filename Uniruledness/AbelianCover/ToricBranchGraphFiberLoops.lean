import Mathlib.Analysis.Convex.Contractible
import Uniruledness.AbelianCover.ToricBranchGraphFiberProduct

/-!
# Moving regular affine loops to a single punctured fiber
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

private abbrev B := Fin 2 → ℂ

def toricBranchGraphFiberInclusion (v : B) :
    C(ToricBranchGraphFiber v, ToricBranchGraphComplement) :=
  ⟨fun w => ⟨(v, w.val), w.property⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

def toricBranchGraphSectionFiberPoint (v : B) : ToricBranchGraphFiber v :=
  ⟨(toricBranchGraphSection v).val.2, (toricBranchGraphSection v).property⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the full affine complement, every loop in the regular part based at the
section is homotopic to a loop in the corresponding single fiber. -/
theorem toricBranchGraphRegularLoop_homotopic_fiber (v : ToricBranchGraphRegularBase)
    (p : Path (toricBranchGraphRegularSection v) (toricBranchGraphRegularSection v)) :
    ∃ q : Path (toricBranchGraphSectionFiberPoint v.val) (toricBranchGraphSectionFiberPoint v.val),
      (p.map toricBranchGraphRegularInclusion.continuous).Homotopic
        (q.map (toricBranchGraphFiberInclusion v.val).continuous) := by
  let π := toricBranchGraphRegularProjection
  let s := toricBranchGraphRegularSection
  let incl := toricBranchGraphRegularInclusion
  let α := sectionProjectedLoop π s (o := s v) rfl p
  have hF : IsFiberPathClass π ((mk p).trans (mk α).symm) :=
    fiberPathClass_difference_sectionProjectedLoop π toricBranchGraphRegularProjection_hasFiberProductCharts
      s toricBranchGraphRegularSection_rightInverse toricBranchGraphRegularProjection_fiber_isPathConnected rfl p
  obtain ⟨r, hr, hπr⟩ := hF
  let w (t : I) : ToricBranchGraphFiber v.val :=
    ⟨(r t).val.2, fun i => congrArg Subtype.val (hπr t) ▸ (r t).property i⟩
  let q : Path (toricBranchGraphSectionFiberPoint v.val) (toricBranchGraphSectionFiberPoint v.val) :=
    { toFun := w
      continuous_toFun := (continuous_snd.comp (continuous_subtype_val.comp r.continuous)).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : ToricBranchGraphRegularComplement => z.val.2) r.source)
      target' := Subtype.ext (congrArg (fun z : ToricBranchGraphRegularComplement => z.val.2) r.target) }
  have hq : q.map (toricBranchGraphFiberInclusion v.val).continuous = r.map incl.continuous := by
    apply DFunLike.ext
    intro t
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (hπr t)).symm rfl)
  let β : Path v.val v.val := (p.map π.continuous).map (continuous_subtype_val : Continuous (Subtype.val :
    ToricBranchGraphRegularBase → B))
  have hα : α.map incl.continuous = β.map toricBranchGraphSection.continuous :=
    DFunLike.ext _ _ fun _ => rfl
  have hNull : (α.map incl.continuous).Homotopic (Path.refl (incl (s v))) := by
    rw [hα]
    exact (SimplyConnectedSpace.paths_homotopic β (Path.refl v.val)).map toricBranchGraphSection
  have hNull' : (mk α).map incl = refl (incl (s v)) := by
    rw [← mk_map, ← mk_refl]
    exact Quotient.sound hNull
  have hRefl : (refl (incl (s v))).symm = refl (incl (s v)) := by
    change mk (Path.refl (incl (s v))).symm = mk (Path.refl (incl (s v)))
    rw [Path.refl_symm]
  refine ⟨q, Path.Homotopic.Quotient.eq.mp ?_⟩
  rw [hq, mk_map, mk_map, hr, productPath_map_trans, productPath_map_symm, hNull', hRefl, trans_refl]

end

end Uniruledness.AbelianCover
