import Uniruledness.AbelianCover.SimplyConnectedCapFundamentalGroupKernel
import Uniruledness.AbelianCover.TransportedLoopNormalClosure

/-! In a connected overlap, the transported loops normally
generate the same subgroup as the based inclusion map. -/

namespace Uniruledness.AbelianCover

open Function Set Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Inclusion of the common overlap into the left set. -/
def overlapLeftInclusion (U V : Set X) : C(↥(U ∩ V), U) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1600 in
set_option backward.isDefEq.respectTransparency false in
/-- Choosing any basepoint in a path-connected overlap
removes the need to quantify over transported local loops
in the normal subgroup of the van Kampen quotient. -/
theorem normalClosure_denseChartBasedLoops_eq_overlap_range
    {U V : Set X} (hUV : IsPathConnected (U ∩ V)) (o : ↥(U ∩ V)) :
    let j := overlapLeftInclusion U V
    Subgroup.normalClosure (denseChartBasedLoops U (fun _ : Unit => V) (j o)) =
      Subgroup.normalClosure (range (FundamentalGroup.map j o)) := by
  let j := overlapLeftInclusion U V
  let N := Subgroup.normalClosure (range (FundamentalGroup.map j o))
  let : PathConnectedSpace ↑(U ∩ V) := isPathConnected_iff_pathConnectedSpace.mp hUV
  let D := denseChartBasedLoops U (fun _ : Unit => V) (j o)
  change Subgroup.normalClosure D = N
  apply le_antisymm <;> apply Subgroup.normalClosure_le_normal
  · intro g hg
    obtain ⟨i, a, r, p, hp, he⟩ := (show g ∈ D from hg)
    subst g
    have ha : a.val ∈ V := by simpa only [p.source] using hp 0
    let b : ↥(U ∩ V) := ⟨a.val, a.property, ha⟩
    let P : Path b b :=
      { toContinuousMap := ⟨fun t => ⟨(p t).val, (p t).property, hp t⟩,
          (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
        source' := Subtype.ext (congrArg (fun x : U => x.val) p.source)
        target' := Subtype.ext (congrArg (fun x : U => x.val) p.target) }
    let s := (PathConnectedSpace.joined o b).somePath
    have hP : P.map j.continuous = p := Path.ext (funext fun _ => rfl)
    have hs : transportedLoop (s.map j.continuous) p ∈ N := by
      apply Subgroup.subset_normalClosure
      refine ⟨transportedLoop s P, ?_⟩
      rw [fundamentalGroup_map_transportedLoop, hP]
    exact (transportedLoop_mem_normal_iff N _ _ p).mpr hs
  · intro g hg
    change g ∈ range (FundamentalGroup.map j o) at hg
    obtain ⟨q, rfl⟩ := hg
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath q)
    have hq : q = FundamentalGroup.fromPath (mk p) := by
      change mk p = FundamentalGroup.toPath q at hp
      exact (congrArg (fun w : Path.Homotopic.Quotient o o => FundamentalGroup.fromPath w) hp).symm
    let P := p.map j.continuous
    rw [hq]
    apply Subgroup.subset_normalClosure
    change FundamentalGroup.map j o (FundamentalGroup.fromPath (mk p)) ∈ D
    refine ⟨(), j o, Path.refl (j o), P, fun t => (p t).property.2, ?_⟩
    change FundamentalGroup.fromPath ((mk p).map j) =
      FundamentalGroup.fromPath (mk (((Path.refl (j o)).trans P).trans (Path.refl (j o)).symm))
    apply congrArg FundamentalGroup.fromPath
    rw [← mk_map]
    simp [P, mk_trans, mk_refl, refl_trans, trans_refl]

end

end Uniruledness.AbelianCover
