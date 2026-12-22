import Uniruledness.AbelianCover.CommonPointOpenCoverLoops
import Uniruledness.AbelianCover.FundamentalGroupProductModels

/-! Attaching a simply connected piece along a path-connected overlap
does not add fundamental group generators. -/

namespace Uniruledness.AbelianCover

open Function Set Topology Path.Homotopic.Quotient

noncomputable section

private def pathIntoSet {X : Type*} [TopologicalSpace X] {A : Set X} {x y : A}
    (p : Path x.1 y.1) (hp : ∀ t, p t ∈ A) : Path x y :=
  ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩

/-- If the second set of a two-piece open cover is simply connected,
and the overlap is path connected, every fundamental group class is
represented by a loop in the first set. -/
theorem fundamentalGroup_map_surjective_of_openCover_simplyConnectedRight
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hCover : U ∪ V = univ)
    (hUP : IsPathConnected U) (hVS : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    (o : ↥(U ∩ V)) :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
      (⟨o.1, o.2.1⟩ : U)) := by
  let A : Bool → Set X := fun b => if b then V else U
  have hOpen (b : Bool) : IsOpen (A b) := by
    cases b
    · exact hU
    · exact hV
  have hC (x : X) : ∃ b, x ∈ A b := by
    have hx : x ∈ U ∪ V := hCover.symm ▸ mem_univ _
    exact hx.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have hP (b c : Bool) : IsPathConnected (A b ∩ A c) := by
    cases b <;> cases c
    · change IsPathConnected (U ∩ U)
      simpa only [inter_self] using hUP
    · exact hUV
    · exact inter_comm U V ▸ hUV
    · change IsPathConnected (V ∩ V)
      simpa only [inter_self] using hVS.isPathConnected
  have ho (b : Bool) : o.1 ∈ A b := by
    cases b
    · exact o.2.1
    · exact o.2.2
  let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let oU : U := ⟨o.1, o.2.1⟩
  let F := FundamentalGroup.map i oU
  have hGen := fundamentalGroup_closure_eq_top_of_commonPoint_openCover A hOpen hC hP o.1 ho
  have hLe : Subgroup.closure (commonPointOpenCoverLoops A o.1) ≤ F.range := by
    apply (Subgroup.closure_le F.range).mpr
    rintro _ ⟨b, p, hp, rfl⟩
    cases b
    · let q : Path oU oU := pathIntoSet p hp
      refine ⟨FundamentalGroup.fromPath (mk q), ?_⟩
      have hq : q.map i.continuous = p := DFunLike.ext _ _ (fun _ => rfl)
      exact congrArg (fun s => FundamentalGroup.fromPath (mk s)) hq
    · let oV : V := ⟨o.1, o.2.2⟩
      let q : Path oV oV := pathIntoSet p hp
      let := hVS.simplyConnectedSpace
      let j : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
      have hq : q.map j.continuous = p := DFunLike.ext _ _ (fun _ => rfl)
      have hTrivial : FundamentalGroup.fromPath (mk q) = (1 : FundamentalGroup V oV) :=
        Subsingleton.elim _ _
      have hImage := congrArg (FundamentalGroup.map j oV) hTrivial
      change FundamentalGroup.fromPath (mk (q.map j.continuous)) = FundamentalGroup.map j oV 1 at hImage
      rw [hq, map_one] at hImage
      exact ⟨1, (map_one F).trans hImage.symm⟩
  rw [hGen] at hLe
  exact fun g => hLe (Subgroup.mem_top g)

/-- Products of simply connected spaces are simply connected. -/
theorem simplyConnectedSpace_prod_of_simplyConnected
    (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  rintro ⟨x, y⟩ q
  let D := fundamentalGroupProdEquiv x y
  have h : FundamentalGroup.fromPath (mk q) = (1 : FundamentalGroup (X × Y) (x, y)) :=
    D.injective (Subsingleton.elim _ _)
  exact eq.mp (congrArg FundamentalGroup.toPath h)

end

end Uniruledness.AbelianCover
