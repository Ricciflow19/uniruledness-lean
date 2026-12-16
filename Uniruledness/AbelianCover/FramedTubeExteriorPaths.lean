import Uniruledness.AbelianCover.FramedTubeRelativeAvoidance
import Uniruledness.AbelianCover.FramedTubeRadialPushOff
import Mathlib.Topology.Homotopy.Path

/-! Connecting paths can be pushed off a framed core and out of a
smaller tube while retaining their endpoints in the exterior. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped Topology unitInterval

noncomputable section

universe u

variable {E V W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace W]

/-- Move a path to the exterior of the smaller tube in its ambient
relative homotopy class. Its tracks stay in the open tube or are fixed. -/
theorem framedTube_path_homotopy_to_exterior
    (tube : OpenPartialHomeomorph (sphere (0 : E) 1 × V) W)
    {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (hDim : 1 < finrank ℝ V) {x y : W} (p : Path x y) (hx : a < ρ x) (hy : a < ρ y) :
    ∃ q : Path x y, ∃ H : p.Homotopy q,
      (∀ s, a < ρ (q s)) ∧
      (∀ t s, b ≤ ρ (p s) → H (t, s) = p s) ∧
      ∀ t s, ρ (p s) < b → ρ (H (t, s)) < b := by
  let P := {z : W | 0 < ρ z}
  let c := (a + min b (min (ρ x) (ρ y))) / 2
  have hMin : a < min b (min (ρ x) (ρ y)) := lt_min hab (lt_min hx hy)
  have hac : a < c := by dsimp [c]; linarith
  have hcMin : c ≤ min b (min (ρ x) (ρ y)) := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith [min_le_left b (min (ρ x) (ρ y))]
  have hcx : c ≤ ρ x := (hcMin.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcy : c ≤ ρ y := (hcMin.trans (min_le_right _ _)).trans (min_le_right _ _)
  let emb : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let ret : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc (h := zero_le_one)⟩
  have hRet : LeftInverse ret emb := fun z => projIcc_val zero_le_one z
  have hEnds : IsCompact ({0, 1} : Set I) := (isCompact_singleton (x := (1 : I))).insert 0
  have hEnd (s : I) (hs : s ∈ ({0, 1} : Set I)) : 0 < ρ (p s) := by
    rcases (show s = 0 ∨ s = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using hs) with h | h
    · rw [h, p.source]
      exact ha.trans hx
    · rw [h, p.target]
      exact ha.trans hy
  obtain ⟨g, H, hFix, hStay⟩ := framedTube_exists_supported_relative_push_off tube
    (ha.trans hab) hbr hTube ρ hρ hRadius hBelow emb ret hRet (by simpa using hDim)
    p.toContinuousMap hEnds hEnd
  have hG0 : (g 0).val = x := (H.fst_eq_snd (mem_insert 0 {1})).symm.trans p.source
  have hG1 : (g 1).val = y :=
    (H.fst_eq_snd (mem_insert_of_mem 0 (mem_singleton 1))).symm.trans p.target
  let M := framedTube_radialExterior_motion tube (ha.trans hac) hcb hbr hTube ρ hρ hRadius hBelow
  let f (z : I × I) := M.motion (z.1, g z.2)
  have hF : Continuous f := M.motion.continuous.comp
    (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  have hF0 (t : I) : f (t, 0) = x :=
    (M.fix (t, g 0) (by simpa only [hG0] using hcx)).trans hG0
  have hF1 (t : I) : f (t, 1) = y :=
    (M.fix (t, g 1) (by simpa only [hG1] using hcy)).trans hG1
  let q : Path x y := {
    toFun := fun s => f (1, s)
    continuous_toFun := hF.comp (continuous_const.prodMk continuous_id)
    source' := hF0 1
    target' := hF1 1 }
  let K : ((⟨Subtype.val, continuous_subtype_val⟩ : C(P, W)).comp g).HomotopyRel
      q.toContinuousMap {0, 1} := {
    toFun := f
    continuous_toFun := hF
    map_zero_left := fun s => M.start (g s)
    map_one_left := fun _ => rfl
    prop' := by
      intro t s hs
      rcases (show s = 0 ∨ s = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using hs) with h | h
      · exact h ▸ (hF0 t).trans hG0.symm
      · exact h ▸ (hF1 t).trans hG1.symm }
  have hG (s : I) : (g s).val = H (1, s) := (H.apply_one s).symm
  refine ⟨q, H.trans K, fun s => hac.trans_le (M.finish (g s)), ?_, ?_⟩
  · intro t s hs
    change (H.trans K) (t, s) = p s
    rw [ContinuousMap.HomotopyRel.trans_apply]
    split
    · exact hFix _ s hs
    · have hGs : (g s).val = p s := (hG s).trans (hFix 1 s hs)
      exact (M.fix (_, g s) (hcb.le.trans (hGs.symm ▸ hs))).trans hGs
  · intro t s hs
    change ρ ((H.trans K) (t, s)) < b
    rw [ContinuousMap.HomotopyRel.trans_apply]
    split
    · exact hStay _ s hs
    · have hGs : ρ (g s).val < b := (hG s).symm ▸ hStay 1 s hs
      exact (M.radius_le_max (_, g s)).trans_lt (max_lt hGs hcb)

/-- Two points in the exterior that can be joined in the ambient
space can also be joined in the exterior, when the core has normal
codimension at least two. -/
theorem framedTube_radialExterior_joined
    (tube : OpenPartialHomeomorph (sphere (0 : E) 1 × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (hDim : 1 < finrank ℝ V) (x y : {z : W | a < ρ z})
    (hPath : Joined x.val y.val) : Joined x y := by
  obtain ⟨q, _, hq, _, _⟩ := framedTube_path_homotopy_to_exterior tube ha (hac.trans hcb) hbr
    hTube ρ hρ hRadius hBelow hDim hPath.some x.property y.property
  exact ⟨{
    toFun := fun s => ⟨q s, hq s⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }⟩

end

end Uniruledness.AbelianCover
