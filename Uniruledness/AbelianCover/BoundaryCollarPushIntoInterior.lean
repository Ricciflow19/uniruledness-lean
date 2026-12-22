import Uniruledness.AbelianCover.BoundarylessInteriorAtlas
import Mathlib.Topology.Homotopy.Equiv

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

/-- A compact full boundary collar pushes the manifold into its
interior, preserving the interior throughout the homotopy. -/
theorem exists_homotopy_push_full_boundary_collar_preserving_interior
    {M P : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace P] [CompactSpace P]
    (O : Set M) (U : Opens M) (e : (P × CollarTime) ≃ₜ U)
    (hBoundary : Oᶜ ⊆ U) (hPositive : ∀ p t, 0 < t.val → (e (p, t)).val ∈ O) :
    ∃ (g : C(M, M)) (H : (ContinuousMap.id M).Homotopy g),
      (∀ y, g y ∈ O) ∧ (∀ t y, H (t, g y) = g y) ∧
      ∀ t y, y ∈ O → H (t, y) ∈ O := by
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
  have hZero (y : M) : R (0, y) = y := by
    by_cases h : y ∈ U
    · let v := e.symm ⟨y, h⟩
      change R (0, y) = y
      rw [show R (0, y) = (e (v.1, collarPushTime 0 v.2)).val from dite_eq_left h, collarPushTime_zero]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, h⟩)
    · exact dite_eq_right h
  have hInside (y : M) : g y ∈ O := by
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

  let H : (ContinuousMap.id M).Homotopy g :=
    { toFun := R, continuous_toFun := hR, map_zero_left := hZero, map_one_left := fun _ => rfl }
  refine ⟨g, H, hInside, ?_, ?_⟩
  · intro t y
    change R (t, R (1, y)) = R (1, y)
    by_cases hy : y ∈ U
    · let v := e.symm ⟨y, hy⟩
      let v' := (v.1, collarPushTime 1 v.2)
      have he : R (1, y) = (e v').val := dite_eq_left hy
      rw [he]
      change R (t, (e v').val) = (e v').val
      have hv' : (e v').val ∈ U := (e v').property
      have hvTime : 1 / 2 ≤ v'.2.val := le_max_right _ _
      unfold R
      rw [dite_eq_left hv']
      change (e ((e.symm (e v')).1, collarPushTime t (e.symm (e v')).2)).val = _
      rw [e.symm_apply_apply, collarPushTime_eq_of_half_le t v'.2 hvTime]
    · rw [show R (1, y) = y from dite_eq_right hy]
      exact dite_eq_right hy
  · intro t y hy
    by_cases ht : t = 0
    · rwa [ht, H.apply_zero]
    · have ht' : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
      by_cases h : y ∈ U
      · let v := e.symm ⟨y, h⟩
        change R (t, y) ∈ O
        rw [show R (t, y) = (e (v.1, collarPushTime t v.2)).val from dite_eq_left h]
        exact hPositive v.1 _ ((by positivity : 0 < t.val / 2).trans_le (le_max_right _ _))
      · change R (t, y) ∈ O
        rwa [show R (t, y) = y from dite_eq_right h]

/-- The collar homotopy is fixed on the image of the final map. -/
theorem exists_homotopy_push_full_boundary_collar_fixed_on_image
    {M P : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace P] [CompactSpace P]
    (O : Set M) (U : Opens M) (e : (P × CollarTime) ≃ₜ U)
    (hBoundary : Oᶜ ⊆ U) (hPositive : ∀ p t, 0 < t.val → (e (p, t)).val ∈ O) :
    ∃ (g : C(M, M)) (H : (ContinuousMap.id M).Homotopy g),
      (∀ y, g y ∈ O) ∧ ∀ t y, H (t, g y) = g y := by
  obtain ⟨g, H, hg, hFixed, _⟩ :=
    exists_homotopy_push_full_boundary_collar_preserving_interior O U e hBoundary hPositive
  exact ⟨g, H, hg, hFixed⟩

/-- The inclusion of the interior of a compactly collared
space is a homotopy equivalence, with inverse given by collar push. -/
theorem exists_full_boundary_collar_interior_homotopyEquiv
    {M P : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace P] [CompactSpace P]
    (O : Set M) (U : Opens M) (e : (P × CollarTime) ≃ₜ U)
    (hBoundary : Oᶜ ⊆ U) (hPositive : ∀ p t, 0 < t.val → (e (p, t)).val ∈ O) :
    ∃ E : ContinuousMap.HomotopyEquiv M O, E.invFun = ContinuousMap.subtypeVal O ∧
      ∀ x, E (E.invFun (E x)) = E x := by
  obtain ⟨g, H, hg, hFixed, hStay⟩ :=
    exists_homotopy_push_full_boundary_collar_preserving_interior O U e hBoundary hPositive
  let G : C(M, O) := ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
  let j := ContinuousMap.subtypeVal O
  let h : C(I × O, O) :=
    ⟨fun z => ⟨H (z.1, z.2.val), hStay z.1 z.2.val z.2.property⟩,
      (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hLeft : (j.comp G).Homotopic (ContinuousMap.id M) := ⟨H.symm⟩
  have hRight : (ContinuousMap.id O).Homotopy (G.comp j) :=
    ⟨h, fun x => Subtype.ext (H.apply_zero x.val), fun x => Subtype.ext (H.apply_one x.val)⟩
  refine ⟨⟨G, j, hLeft, ⟨hRight.symm⟩⟩, rfl, fun x => Subtype.ext ?_⟩
  exact (H.apply_one (g x)).symm.trans (hFixed 1 x)

/-- A compact full boundary collar gives a homotopy from the identity
to an interior-valued map. -/
theorem exists_homotopy_push_full_boundary_collar
    {M P : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace P] [CompactSpace P]
    (O : Set M) (U : Opens M) (e : (P × CollarTime) ≃ₜ U)
    (hBoundary : Oᶜ ⊆ U) (hPositive : ∀ p t, 0 < t.val → (e (p, t)).val ∈ O) :
    ∃ (g : C(M, M)), (ContinuousMap.id M).Homotopic g ∧ ∀ y, g y ∈ O := by
  obtain ⟨g, H, h, _⟩ := exists_homotopy_push_full_boundary_collar_fixed_on_image O U e hBoundary hPositive
  exact ⟨g, ⟨H⟩, h⟩

end

end Uniruledness.AbelianCover
