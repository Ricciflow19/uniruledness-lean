import Uniruledness.AbelianCover.OpenOverlapGluing
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-! Hausdorffness and compactness of an open collar gluing. -/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- If an overlap is a radial strip and the gluing preserves that
coordinate, a pair in the closure of the overlap graph has radial
coordinate in the strip and is still in the graph. -/
theorem isClosed_overlapGraph_of_radialStrip [T2Space N]
    (e : OpenPartialHomeomorph M N) (r : M → ℝ) (s : N → ℝ) (hr : Continuous r) (hs : Continuous s)
    (b : ℝ) (hRight : ∀ y, s y < b) (hSource : e.source = r ⁻¹' Iio b)
    (hRadial : ∀ x ∈ e.source, r x = s (e x)) :
    IsClosed {p : M × N | p.1 ∈ e.source ∧ e p.1 = p.2} := by
  let D := {p : M × N | r p.1 = s p.2}
  have hD : IsClosed D := isClosed_eq (hr.comp continuous_fst) (hs.comp continuous_snd)
  have hSourceD (p : M × N) (hp : p ∈ D) : p.1 ∈ e.source := by
    have hEq : r p.1 = s p.2 := hp
    rw [hSource]
    change r p.1 < b
    rw [hEq]
    exact hRight p.2
  let F (p : M × N) := (e p.1, p.2)
  have hF : ContinuousOn F D :=
    (e.continuousOn_toFun.comp continuous_fst.continuousOn hSourceD).prodMk continuous_snd.continuousOn
  have hClosed : IsClosed (D ∩ F ⁻¹' diagonal N) := by
    simpa only [inter_comm] using hF.preimage_isClosed_of_isClosed hD isClosed_diagonal
  convert hClosed using 1
  ext p
  constructor
  · rintro ⟨hx, hEq⟩
    exact ⟨(hRadial p.1 hx).trans (congrArg s hEq), hEq⟩
  · rintro ⟨hp, he⟩
    exact ⟨hSourceD p hp, he⟩

/-- Cut each of two collared pieces at one common intermediate radius.
If the two retained cores are compact, their smooth-overlap gluing is
compact Hausdorff. -/
theorem collaredOpenOverlapGlue_compactHausdorff [T2Space M] [T2Space N]
    (e : OpenPartialHomeomorph M N) (r : M → ℝ) (s : N → ℝ) (hr : Continuous r) (hs : Continuous s)
    (a c b : ℝ) (hac : a < c) (hcb : c < b)
    (hRight : ∀ y, s y < b)
    (hSource : e.source = r ⁻¹' Iio b) (hTarget : e.target = s ⁻¹' Ioi a)
    (hRadial : ∀ x ∈ e.source, r x = s (e x))
    (hK : IsCompact {x | c ≤ r x}) (hL : IsCompact {y | s y ≤ c}) :
    CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) := by
  refine ⟨openOverlapGlue_compactSpace e hK hL ?_ ?_,
    openOverlapGlue_t2Space (isClosed_overlapGraph_of_radialStrip e r s hr hs b hRight hSource hRadial)⟩
  · intro x hx
    have hxc : r x < c := lt_of_not_ge hx
    have hxs : x ∈ e.source := by rw [hSource]; exact hxc.trans hcb
    refine ⟨hxs, ?_⟩
    change s (e x) ≤ c
    rw [← hRadial x hxs]
    exact hxc.le
  · intro y hy
    have hyc : c < s y := lt_of_not_ge hy
    have hyt : y ∈ e.target := by rw [hTarget]; exact hac.trans hyc
    refine ⟨hyt, ?_⟩
    change c ≤ r (e.symm y)
    rw [hRadial _ (e.map_target hyt), e.right_inv hyt]
    exact hyc.le

end

end Uniruledness.AbelianCover
