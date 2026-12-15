import Uniruledness.AbelianCover.BoundarylessInteriorAtlas
import Mathlib.Topology.Homotopy.Basic

/-! A full topological boundary collar pushes the whole manifold into
its interior by a homotopy fixed off a compact collar strip. -/

namespace Uniruledness.AbelianCover

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

private abbrev CollarTime := Set.Ico (0 : ℝ) 1
private abbrev CollarStrip := Set.Icc (0 : ℝ) (1 / 2)

private def collarPushTime (t : I) (s : CollarTime) : CollarTime :=
  ⟨max s.val (t.val / 2), le_trans s.property.1 (le_max_left _ _),
    max_lt s.property.2 (by linarith [t.property.2])⟩

private theorem continuous_collarPushTime :
    Continuous (fun z : I × CollarTime => collarPushTime z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).max
    ((continuous_subtype_val.comp continuous_fst).div_const _)

private theorem collarPushTime_zero (s : CollarTime) : collarPushTime 0 s = s := by
  apply Subtype.ext
  change max s.val ((0 : ℝ) / 2) = s.val
  rw [zero_div, max_eq_left s.property.1]

private theorem collarPushTime_eq_of_half_le (t : I) (s : CollarTime)
    (hs : 1 / 2 ≤ s.val) : collarPushTime t s = s := by
  apply Subtype.ext
  change max s.val (t.val / 2) = s.val
  exact max_eq_left (by linarith [t.property.2])

/-- A compact full boundary collar gives a homotopy from the identity
to an interior-valued map. The collar map need only be a homeomorphism. -/
theorem exists_homotopy_push_full_boundary_collar
    {M P : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace P] [CompactSpace P]
    (O : Set M) (U : Opens M) (e : (P × CollarTime) ≃ₜ U)
    (hBoundary : Oᶜ ⊆ U) (hPositive : ∀ p t, 0 < t.val → (e (p, t)).val ∈ O) :
    ∃ (g : C(M, M)), (ContinuousMap.id M).Homotopic g ∧ ∀ y, g y ∈ O := by
  classical
  let j : CollarStrip → CollarTime := fun s => ⟨s.val, s.property.1, s.property.2.trans_lt (by norm_num)⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let zMap (z : P × CollarStrip) : M := e (z.1, j z.2)
  have hZ : Continuous zMap := continuous_subtype_val.comp
    (e.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd)))
  let : CompactSpace CollarStrip := isCompact_iff_compactSpace.mp isCompact_Icc
  let K := range zMap
  have hK : IsClosed K := (isCompact_range hZ).isClosed
  have hKU : K ⊆ U := by rintro _ ⟨z, rfl⟩; exact (e (z.1, j z.2)).property
  let R (z : I × M) : M :=
    if h : z.2 ∈ U then
      let v := e.symm ⟨z.2, h⟩
      (e (v.1, collarPushTime z.1 v.2)).val
    else z.2
  have hUo : IsOpen (Prod.snd ⁻¹' (U : Set M) : Set (I × M)) := U.2.preimage continuous_snd
  have hKo : IsOpen (Prod.snd ⁻¹' Kᶜ : Set (I × M)) := hK.isOpen_compl.preimage continuous_snd
  have hRU : ContinuousOn R (Prod.snd ⁻¹' (U : Set M)) := by
    let v : (Prod.snd ⁻¹' (U : Set M) : Set (I × M)) → P × CollarTime :=
      e.symm ∘ fun y => ⟨y.val.2, y.property⟩
    have hv : Continuous v := e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    let t : (Prod.snd ⁻¹' (U : Set M) : Set (I × M)) → I := fun y => y.val.1
    have ht : Continuous t := continuous_fst.comp continuous_subtype_val
    have hCalc : Continuous (fun y => (e ((v y).1, collarPushTime (t y) (v y).2)).val) :=
      continuous_subtype_val.comp (e.continuous.comp
        (hv.fst.prodMk (continuous_collarPushTime.comp (ht.prodMk hv.snd))))
    apply (continuousOn_iff_continuous_domRestrict).mpr _
    refine hCalc.congr fun y => ?_
    have hy : y.val.2 ∈ U := y.property
    change (e ((v y).1, collarPushTime (t y) (v y).2)).val = R y.val
    simp only [R, dite_eq_left hy, v, t, comp_apply]
  have hRK : ContinuousOn R (Prod.snd ⁻¹' Kᶜ : Set (I × M)) := by
    apply continuous_snd.continuousOn.congr
    rintro ⟨t, y⟩ hy
    by_cases h : y ∈ U
    · let v := e.symm ⟨y, h⟩
      have hv : 1 / 2 ≤ v.2.val := by
        by_contra! hh
        have hEq : e v = ⟨y, h⟩ := e.apply_symm_apply _
        exact hy ⟨(v.1, ⟨v.2.val, v.2.property.1, hh.le⟩), congrArg Subtype.val hEq⟩
      rw [show R (t, y) = (e (v.1, collarPushTime t v.2)).val from dite_eq_left h]
      rw [collarPushTime_eq_of_half_le t v.2 hv]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, h⟩)
    · exact dite_eq_right h
  have hUnion : (Prod.snd ⁻¹' (U : Set M) : Set (I × M)) ∪ Prod.snd ⁻¹' Kᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z.2 ∈ K
    · exact Or.inl (hKU h)
    · exact Or.inr h
  have hR : Continuous R := continuousOn_univ.mp (hUnion ▸ hRU.union_of_isOpen hRK hUo hKo)
  let g : C(M, M) := ⟨fun y => R (1, y), hR.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ⟨{ toFun := R, continuous_toFun := hR, map_zero_left := ?_, map_one_left := fun _ => rfl }⟩, ?_⟩
  · intro y
    by_cases h : y ∈ U
    · let v := e.symm ⟨y, h⟩
      change R (0, y) = y
      rw [show R (0, y) = (e (v.1, collarPushTime 0 v.2)).val from dite_eq_left h, collarPushTime_zero]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, h⟩)
    · exact dite_eq_right h
  · intro y
    by_cases h : y ∈ U
    · let v := e.symm ⟨y, h⟩
      change R (1, y) ∈ O
      rw [show R (1, y) = (e (v.1, collarPushTime 1 v.2)).val from dite_eq_left h]
      apply hPositive
      change 0 < max v.2.val ((1 : ℝ) / 2)
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
    · change R (1, y) ∈ O
      rw [show R (1, y) = y from dite_eq_right h]
      exact not_not.mp (fun ho => h (hBoundary ho))

end

end Uniruledness.AbelianCover
