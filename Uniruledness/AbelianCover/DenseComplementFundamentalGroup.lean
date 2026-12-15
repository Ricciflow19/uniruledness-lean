import Uniruledness.AbelianCover.DenseChartFundamentalGroupKernel
import Uniruledness.AbelianCover.LocalBranchComplementConnected
import Uniruledness.AbelianCover.SimplyConnectedChartCover

/-! A dense complement with simply connected intersections in a
simply connected chart basis has the ambient fundamental group. -/

namespace Uniruledness.AbelianCover

open Function Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]

private theorem denseChartBasedLoop_eq_one_of_simplyConnectedIntersection
    {D U : Set X} {o a : D} (r : Path o a) (q : Path a a)
    (hq : ∀ s, (q s).1 ∈ U) (h : IsSimplyConnected (D ∩ U)) :
    FundamentalGroup.fromPath (mk ((r.trans q).trans r.symm)) = 1 := by
  let := h.simplyConnectedSpace
  have ha : a.1 ∈ U := by simpa only [q.source] using hq 0
  let x : ↥(D ∩ U) := ⟨a.1, a.2, ha⟩
  let q' : Path x x :=
    ⟨⟨fun s => ⟨(q s).1, (q s).2, hq s⟩,
      (continuous_subtype_val.comp q.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun y : D => y.1) q.source), Subtype.ext (congrArg (fun y : D => y.1) q.target)⟩
  let j : C(↥(D ∩ U), D) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hq' : q'.map j.continuous = q := DFunLike.ext _ _ (fun _ => rfl)
  have hh := (SimplyConnectedSpace.paths_homotopic q' (Path.refl x)).map j
  have hr : (Path.refl x).map j.continuous = Path.refl a := rfl
  rw [hq', hr] at hh
  have hq₀ : mk q = Path.Homotopic.Quotient.refl a := (eq.mpr hh).trans (mk_refl a)
  rw [mk_trans, mk_trans, mk_symm, hq₀, trans_refl, trans_symm]
  rfl

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Inclusion induces an isomorphism on fundamental groups when the
dense subset meets a simply connected open basis in simply connected
sets. -/
theorem fundamentalGroup_map_bijective_of_dense_complement_chartBasis
    [ConnectedSpace X] (D : Set X) (hDense : Dense D)
    (hBasis : ∀ x : X, ∀ O : Set X, IsOpen O → x ∈ O →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsSimplyConnected U ∧ IsSimplyConnected (D ∩ U))
    (o : D) :
    Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, X)) o) := by
  have hInter {W : Set X} (hW : IsOpen W) (hWP : IsPathConnected W) : IsPathConnected (D ∩ W) :=
    isPathConnected_inter_of_dense_of_local_basis D hDense
      (fun x O hO hx => by
        obtain ⟨U, hU, hxU, hUO, _, hDU⟩ := hBasis x O hO hx
        exact ⟨U, hU, hxU, hUO, hDU.isPathConnected⟩) hW hWP
  let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_of_dense_of_local_intersections D hDense (fun x => by
      obtain ⟨U, hU, hxU, _, _, hDU⟩ := hBasis x univ isOpen_univ (mem_univ _)
      exact ⟨U, hU, hxU, hDU.isPathConnected⟩))
  choose U hO hMem hSub hS hDS using fun x : X => hBasis x univ isOpen_univ (mem_univ x)
  have hCover (x : X) : ∃ i, x ∈ U i := ⟨x, hMem x⟩
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [fundamentalGroup_map_ker_eq_normalClosure_of_dense_openCover hDense (fun _ => hInter)
      U hO hCover hS, Subgroup.normalClosure_eq_bot_iff]
    rintro _ ⟨i, a, r, p, hp, rfl⟩
    exact mem_singleton_iff.mpr (denseChartBasedLoop_eq_one_of_simplyConnectedIntersection r p hp (hDS i))
  · intro g
    obtain ⟨q, hq⟩ := pathQuotient_map_surjective_of_dense_chartCover D hDense U hO hCover hS
      (fun i => (hDS i).isPathConnected) (FundamentalGroup.toPath g)
    exact ⟨FundamentalGroup.fromPath q, congrArg FundamentalGroup.fromPath hq⟩

end

end Uniruledness.AbelianCover
