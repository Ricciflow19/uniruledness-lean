import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Restrict an open partial homeomorphism that preserves a height to a level. -/

namespace Uniruledness.AbelianCover

open Function Set Topology

noncomputable section

variable {M N Y : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- If a chart transition preserves height, it restricts to an open
partial homeomorphism of the corresponding level sets. The supplied
points are used outside the chart domains. -/
def restrictOpenPartialHomeomorphToLevel (e : OpenPartialHomeomorph M N)
    (f : M → Y) (g : N → Y) (a : Y) (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (p : {x // f x = a}) (q : {y // g y = a}) :
    OpenPartialHomeomorph {x // f x = a} {y // g y = a} := by
  classical
  let F (x : {x // f x = a}) : {y // g y = a} :=
    if hx : x.1 ∈ e.source then ⟨e x.1, (hHeight x.1 hx).trans x.2⟩ else q
  let G (y : {y // g y = a}) : {x // f x = a} :=
    if hy : y.1 ∈ e.target then
      ⟨e.symm y.1, by
        have h := hHeight (e.symm y.1) (e.map_target hy)
        rw [e.right_inv hy] at h
        exact h.symm.trans y.2⟩
    else p
  have hF (x : {x // f x = a}) (hx : x.1 ∈ e.source) : (F x).1 = e x.1 := by
    simp only [F, dite_eq_left hx]
  have hG (y : {y // g y = a}) (hy : y.1 ∈ e.target) : (G y).1 = e.symm y.1 := by
    simp only [G, dite_eq_left hy]
  refine
    { toFun := F
      invFun := G
      source := Subtype.val ⁻¹' e.source
      target := Subtype.val ⁻¹' e.target
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage continuous_subtype_val
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change (F x).1 ∈ e.target
    rw [hF x hx]
    exact e.map_source hx
  · intro y hy
    change (G y).1 ∈ e.source
    rw [hG y hy]
    exact e.map_target hy
  · intro x hx
    have hFx : (F x).1 ∈ e.target := by rw [hF x hx]; exact e.map_source hx
    apply Subtype.ext
    change (G (F x)).1 = x.1
    rw [hG (F x) hFx, hF x hx, e.left_inv hx]
  · intro y hy
    have hGy : (G y).1 ∈ e.source := by rw [hG y hy]; exact e.map_target hy
    apply Subtype.ext
    change (F (G y)).1 = y.1
    rw [hF (G y) hGy, hG y hy, e.right_inv hy]
  · refine (IsInducing.subtypeVal (t := {y : N | g y = a})).continuousOn_iff.mpr ?_
    exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr hF
  · refine (IsInducing.subtypeVal (t := {x : M | f x = a})).continuousOn_iff.mpr ?_
    exact (e.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr hG

@[simp]
theorem restrictOpenPartialHomeomorphToLevel_source (e : OpenPartialHomeomorph M N)
    (f : M → Y) (g : N → Y) (a : Y) (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (p : {x // f x = a}) (q : {y // g y = a}) :
    (restrictOpenPartialHomeomorphToLevel e f g a hHeight p q).source = Subtype.val ⁻¹' e.source := rfl

@[simp]
theorem restrictOpenPartialHomeomorphToLevel_target (e : OpenPartialHomeomorph M N)
    (f : M → Y) (g : N → Y) (a : Y) (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (p : {x // f x = a}) (q : {y // g y = a}) :
    (restrictOpenPartialHomeomorphToLevel e f g a hHeight p q).target = Subtype.val ⁻¹' e.target := rfl

theorem restrictOpenPartialHomeomorphToLevel_apply (e : OpenPartialHomeomorph M N)
    (f : M → Y) (g : N → Y) (a : Y) (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (p : {x // f x = a}) (q : {y // g y = a}) (x : {x // f x = a}) (hx : x.1 ∈ e.source) :
    (restrictOpenPartialHomeomorphToLevel e f g a hHeight p q x).1 = e x.1 := by
  classical
  change ((if h : x.1 ∈ e.source then ⟨e x.1, (hHeight x.1 h).trans x.2⟩ else q) :
    {y // g y = a}).1 = _
  rw [dite_eq_left hx]

theorem restrictOpenPartialHomeomorphToLevel_symm_apply (e : OpenPartialHomeomorph M N)
    (f : M → Y) (g : N → Y) (a : Y) (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (p : {x // f x = a}) (q : {y // g y = a}) (y : {y // g y = a}) (hy : y.1 ∈ e.target) :
    ((restrictOpenPartialHomeomorphToLevel e f g a hHeight p q).symm y).1 = e.symm y.1 := by
  classical
  change ((if h : y.1 ∈ e.target then
    (⟨e.symm y.1, by
      have h' := hHeight (e.symm y.1) (e.map_target h)
      rw [e.right_inv h] at h'
      exact h'.symm.trans y.2⟩ : {x // f x = a}) else p)).1 = _
  rw [dite_eq_left hy]

end

end Uniruledness.AbelianCover
