import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Separation.Basic

/-!
# Gluing holomorphic extensions from a dense set
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]

omit [NormedSpace ℂ E] in
/-- An open neighborhood of a point meets a dense set arbitrarily
close to that point. -/
theorem mem_closure_inter_dense {s U : Set E} (hs : Dense s) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    x ∈ closure (U ∩ s) := by
  rw [mem_closure_iff]
  intro W hW hxW
  obtain ⟨y, hy, hyS⟩ := hs.inter_open_nonempty (W ∩ U) (hW.inter hU) ⟨x, hxW, hx⟩
  exact ⟨y, hy.1, ⟨hy.2, hyS⟩⟩

/-- Continuous functions on an open set agree whenever they agree
on its intersection with a dense set. -/
theorem continuousOn_eqOn_of_dense_normed {s U : Set E} (hs : Dense s) (hU : IsOpen U)
    {f g : E → F} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : EqOn f g (U ∩ s)) : EqOn f g U := by
  intro x hx
  apply sub_eq_zero.mp
  apply (((hf x hx).continuousAt (hU.mem_nhds hx)).sub
    ((hg x hx).continuousAt (hU.mem_nhds hx))).continuousWithinAt.eq_const_of_mem_closure
      (mem_closure_inter_dense hs hU hx)
  intro y hy
  exact sub_eq_zero.mpr (h hy)

theorem continuousOn_eqOn_of_dense {s U : Set E} (hs : Dense s) (hU : IsOpen U)
    {f g : E → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : EqOn f g (U ∩ s)) : EqOn f g U :=
  continuousOn_eqOn_of_dense_normed hs hU hf hg h

variable [NormedSpace ℂ F]

/-- Holomorphic local extensions of a function on a dense set agree
on overlaps and give a holomorphic function on the whole open set. -/
theorem exists_holomorphic_extension_of_local_dense_extensions_normed
    {s U : Set E} (hs : Dense s) (f : E → F)
    (hLocal : ∀ x ∈ U, ∃ (W : Set E) (g : E → F), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      DifferentiableOn ℂ g W ∧ EqOn g f (W ∩ s)) :
    ∃ g : E → F, DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ s) := by
  classical
  have hChoice (x : U) := hLocal x.val x.property
  choose W g hW hxW hSub hD hEq using hChoice
  let G (x : E) : F := if hx : x ∈ U then g ⟨x, hx⟩ x else 0
  have agree {i j : U} {x : E} (hi : x ∈ W i) (hj : x ∈ W j) : g i x = g j x := by
    have hDiff (k : U) (hk : x ∈ W k) : DifferentiableAt ℂ (g k) x :=
      (hD k x hk).differentiableAt ((hW k).mem_nhds hk)
    have hC : ContinuousWithinAt (fun y => g i y - g j y) (W i ∩ W j ∩ s) x :=
      ((hDiff i hi).continuousAt.sub (hDiff j hj).continuousAt).continuousWithinAt
    apply sub_eq_zero.mp
    apply hC.eq_const_of_mem_closure (mem_closure_inter_dense hs ((hW i).inter (hW j)) ⟨hi, hj⟩)
    intro y hy
    change g i y - g j y = 0
    rw [hEq i ⟨hy.1.1, hy.2⟩, hEq j ⟨hy.1.2, hy.2⟩, sub_self]
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    let i : U := ⟨x, hx⟩
    have hi : x ∈ W i := hxW i
    have h := (hD i x hi).differentiableAt ((hW i).mem_nhds hi)
    apply DifferentiableAt.differentiableWithinAt
    apply h.congr_of_eventuallyEq
    filter_upwards [(hW i).eventually_mem hi] with y hy
    let j : U := ⟨y, hSub i hy⟩
    have hj : y ∈ W j := hxW j
    rw [show G y = g j y from dite_eq_left (hSub i hy)]
    exact agree hj hy
  · intro x hx
    let i : U := ⟨x, hx.1⟩
    exact (dite_eq_left hx.1).trans (hEq i ⟨hxW i, hx.2⟩)

theorem exists_holomorphic_extension_of_local_dense_extensions
    {s U : Set E} (hs : Dense s) (f : E → ℂ)
    (hLocal : ∀ x ∈ U, ∃ (W : Set E) (g : E → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      DifferentiableOn ℂ g W ∧ EqOn g f (W ∩ s)) :
    ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ s) :=
  exists_holomorphic_extension_of_local_dense_extensions_normed hs f hLocal

end

end Uniruledness.AbelianCover
