import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Restricting a finite union to a neighborhood of one disjoint component
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem idealSheaf_comap_iInf_of_isOpenImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type*} [Finite ι] (I : ι → Y.IdealSheafData) :
    (⨅ i, I i).comap f = ⨅ i, (I i).comap f := by
  apply Scheme.IdealSheafData.ext
  funext V
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.comap_iInf]

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each member of a finite family with disjoint supports has a neighborhood
on which its ideal equals the ideal of the full union. -/
theorem disjointIdealSheaf_exists_openRestriction {Z : Scheme.{u}}
    {ι : Type*} [Finite ι] (I : ι → Z.IdealSheafData)
    (h : Pairwise fun i j => Disjoint ((I i).support : Set Z) ((I j).support : Set Z))
    (c : ι) :
    ∃ U : Z.Opens, ((I c).support : Set Z) ⊆ U ∧
      (I c).comap U.ι = (⨅ j, I j).comap U.ι := by
  let V (j : {j : ι // j ≠ c}) : Set Z := ((I j.val).support : Set Z)ᶜ
  let U : Z.Opens := ⟨⋂ j, V j, isOpen_iInter_of_finite
    (fun j => (I j.val).support.isClosed.isOpen_compl)⟩
  have hOff (j : ι) (hj : j ≠ c) : (I j).comap U.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    apply Closeds.ext
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    simp only [Closeds.coe_preimage, Closeds.coe_bot, Set.mem_preimage,
      Set.mem_empty_iff_false, iff_false]
    change x.val ∉ ((I j).support : Set Z)
    exact Set.mem_iInter.mp x.property ⟨j, hj⟩
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    apply Set.mem_iInter.mpr
    intro j
    exact Set.disjoint_left.mp (h j.property.symm) hx
  · rw [idealSheaf_comap_iInf_of_isOpenImmersion U.ι I]
    apply le_antisymm _ (iInf_le _ c)
    apply le_iInf
    intro j
    by_cases hj : j = c
    · subst j
      exact le_rfl
    · rw [hOff j hj]
      exact le_top

end Uniruledness.AbelianCover
