import Uniruledness.AbelianCover.ProperCylindricalEndHeight
import Mathlib.Topology.Homotopy.Equiv

/-! Truncating a cylindrical end does not change homotopy
type. The truncation homotopy fixes the retained region. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (d + 1) → ℝ) M]
variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
variable {I₀ : ModelWithCorners ℝ E H} (C : ProperCylindricalEnd (d := d) I₀ P M)

set_option maxHeartbeats 7200000 in
/-- A cylindrical tail can be pushed to its threshold slice by
a homotopy that preserves the end and fixes all points outside
the open tail. -/
theorem ProperCylindricalEnd.exists_truncation_homotopy (a : ℝ) (ha : 0 < a) :
    ∃ (r : C(M, M)) (F : (ContinuousMap.id M).Homotopy r),
      (∀ x, r x ∉ C.openTail a) ∧
      (∀ t x, x ∉ C.openTail a → F (t, x) = x) ∧
      ∀ t x, x ∈ C.region → F (t, x) ∈ C.region := by
  classical
  let θ (s : I) (u : ℝ) := (1 - s.val) * u + s.val * min a u
  have hθ (s : I) {u : ℝ} (hu : 0 < u) : 0 < θ s u := by
    have hm : 0 < min a u := lt_min ha hu
    have h₀ : 0 ≤ s.val := s.property.1
    have h₁ : 0 ≤ 1 - s.val := sub_nonneg.mpr s.property.2
    calc
      0 < min a u := hm
      _ = (1 - s.val) * min a u + s.val * min a u := by ring
      _ ≤ θ s u := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) h₁) le_rfl
  have hθfix (s : I) {u : ℝ} (hu : u ≤ a) : θ s u = u := by
    simp only [θ, min_eq_right hu]
    ring
  have hθone (u : ℝ) : θ 1 u = min a u := by simp [θ]
  let posTime : Set ℝ := Ioi 0
  let w (s : I) (x : C.region) : C.region :=
    C.identify ((C.identify.symm x).1, (⟨θ s (C.time x), hθ s (C.identify.symm x).2.property⟩ : posTime))
  have hw : Continuous (fun q : I × C.region => w q.1 q.2) := by
    have ht : Continuous (fun q : I × C.region => C.time q.2) :=
      C.contMDiff_time.continuous.comp continuous_snd
    have hθ' : Continuous (fun q : I × C.region => θ q.1 (C.time q.2)) := by
      unfold θ
      fun_prop
    exact C.identify.continuous.comp
      ((continuous_fst.comp (C.identify.symm.continuous.comp continuous_snd)).prodMk
        (hθ'.subtype_mk _))
  have hwfix (s : I) (x : C.region) (hx : C.time x ≤ a) : w s x = x := by
    have he : (⟨θ s (C.time x), hθ s (C.identify.symm x).2.property⟩ : posTime) = (C.identify.symm x).2 :=
      Subtype.ext (hθfix s hx)
    change C.identify ((C.identify.symm x).1, _) = x
    rw [he, Prod.mk.eta, C.identify.apply_symm_apply]
  have hwzero (x : C.region) : w 0 x = x := by
    have he : (⟨θ 0 (C.time x), hθ 0 (C.identify.symm x).2.property⟩ : posTime) = (C.identify.symm x).2 :=
      Subtype.ext (by simp [θ, ProperCylindricalEnd.time])
    change C.identify ((C.identify.symm x).1, _) = x
    rw [he, Prod.mk.eta, C.identify.apply_symm_apply]
  have hwtime (x : C.region) : C.time (w 1 x) ≤ a := by
    change (C.identify.symm (C.identify ((C.identify.symm x).1, _))).2.val ≤ a
    rw [C.identify.symm_apply_apply]
    change θ 1 (C.time x) ≤ a
    rw [hθone]
    exact min_le_left _ _
  let L (q : I × M) : M := if h : q.2 ∈ C.region then (w q.1 ⟨q.2, h⟩).val else q.2
  let U : Set (I × M) := Prod.snd ⁻¹' (C.region : Set M)
  let V : Set (I × M) := Prod.snd ⁻¹' (C.closedTail a)ᶜ
  have hU : IsOpen U := C.region.isOpen.preimage continuous_snd
  have hV : IsOpen V := (C.closed_tail a ha).isOpen_compl.preimage continuous_snd
  have hLU : ContinuousOn L U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hIn : Continuous (fun z : U => (z.val.1, (⟨z.val.2, z.property⟩ : C.region))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine (continuous_subtype_val.comp (hw.comp hIn)).congr fun z => ?_
    change (w z.val.1 ⟨z.val.2, z.property⟩).val = L z.val
    rw [show L z.val = (w z.val.1 ⟨z.val.2, z.property⟩).val from
      dite_eq_left (show z.val.2 ∈ C.region from z.property)]
  have hFixed (t : I) (x : M) (hx : x ∉ C.openTail a) : L (t, x) = x := by
    by_cases h : x ∈ C.region
    · have hx' : C.time ⟨x, h⟩ ≤ a := le_of_not_gt (fun ht => hx ⟨⟨x, h⟩, ht, rfl⟩)
      rw [show L (t, x) = (w t ⟨x, h⟩).val from dite_eq_left h, hwfix t ⟨x, h⟩ hx']
    · exact dite_eq_right h
  have hLV : ContinuousOn L V :=
    continuous_snd.continuousOn.congr fun q hq => hFixed q.1 q.2 (fun h => hq (C.openTail_subset_closedTail a h))
  have hUV : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases h : q.2 ∈ C.closedTail a
    · obtain ⟨x, _, hx⟩ := h
      exact Or.inl (show q.2 ∈ C.region from hx ▸ x.property)
    · exact Or.inr h
  have hL : Continuous L := continuousOn_univ.mp (hUV ▸ hLU.union_of_isOpen hLV hU hV)
  let r : C(M, M) := ⟨fun x => L (1, x), hL.comp (continuous_const.prodMk continuous_id)⟩
  have hStart (x : M) : L (0, x) = x := by
    by_cases hx : x ∈ C.region
    · rw [show L (0, x) = (w 0 ⟨x, hx⟩).val from dite_eq_left hx, hwzero]
    · exact dite_eq_right hx
  refine ⟨r, ⟨⟨L, hL⟩, hStart, fun _ => rfl⟩, ?_, hFixed, ?_⟩
  · intro x hx
    by_cases h : x ∈ C.region
    · obtain ⟨z, hz, he⟩ := hx
      have hR : (z : M) = (w 1 ⟨x, h⟩).val :=
        he.trans (show L (1, x) = (w 1 ⟨x, h⟩).val from dite_eq_left h)
      have hz' : z = w 1 ⟨x, h⟩ := Subtype.ext hR
      exact (not_lt_of_ge (hwtime ⟨x, h⟩)) (hz' ▸ hz)
    · have he : r x = x := dite_eq_right h
      exact h (he ▸ C.openTail_subset_region a hx)
  · intro t x hx
    change L (t, x) ∈ C.region
    rw [show L (t, x) = (w t ⟨x, hx⟩).val from dite_eq_left hx]
    exact (w t ⟨x, hx⟩).property

end

end Uniruledness.AbelianCover
