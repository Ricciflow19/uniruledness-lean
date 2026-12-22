import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Labels of a field-valued lift into a split cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem existsUnique_splitCoverLabelOfRange {W X : Scheme.{u}}
    (I : Type u) (t : W ⟶ ∐ fun _ : I => X) (w : W) (i : I)
    (hRange : Set.range t ⊆ Set.range (Sigma.ι (fun _ : I => X) i)) :
    ∃! i : I, t =
      (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι (fun _ : I => X) i := by
  let F : I → Scheme.{u} := fun _ => X
  let l := IsOpenImmersion.lift (Sigma.ι F i) t hRange
  have hLift : l ≫ Sigma.ι F i = t := IsOpenImmersion.lift_fac _ _ _
  have hProj : t ≫ Sigma.desc (fun _ : I => 𝟙 X) = l := by
    rw [← hLift, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
  have hLabel : t = (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι F i := by
    rw [hProj, hLift]
  refine ⟨i, hLabel, ?_⟩
  intro j hj
  let π := Sigma.desc (fun _ : I => 𝟙 X)
  let z := (t ≫ π) w
  change t = (t ≫ π) ≫ Sigma.ι F j at hj
  have hz : Sigma.ι F j z = Sigma.ι F i z :=
    congrArg (fun f : W ⟶ ∐ F => f w) (hj.symm.trans hLabel)
  have hSigma : (⟨j, z⟩ : Σ i, F i) = ⟨i, z⟩ := by
    apply (sigmaMk F).injective
    rw [sigmaMk_mk, sigmaMk_mk]
    exact hz
  exact congrArg Sigma.fst hSigma

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from a one-point scheme to a coproduct of copies of X
lands in a unique copy, and its projection to X determines its map there. -/
theorem existsUnique_splitCoverPointLabel {W X : Scheme.{u}} [Unique W]
    (I : Type u) (t : W ⟶ ∐ fun _ : I => X) :
    ∃! i : I, t =
      (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι (fun _ : I => X) i := by
  let F : I → Scheme.{u} := fun _ => X
  let w : W := default
  obtain ⟨⟨i, x⟩, hx⟩ := (sigmaMk F).surjective (t w)
  apply existsUnique_splitCoverLabelOfRange I t w i
  rintro _ ⟨y, rfl⟩
  have hy : y = w := Subsingleton.elim _ _
  exact ⟨x, (sigmaMk_mk F i x).symm.trans (hx.trans (congrArg t hy).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The generic point of an integral source determines the unique
summand of a split cover containing the entire morphism. -/
theorem existsUnique_splitCoverIntegralLabel {W X : Scheme.{u}} [IsIntegral W]
    (I : Type u) (t : W ⟶ ∐ fun _ : I => X) :
    ∃! i : I, t =
      (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι (fun _ : I => X) i := by
  let F : I → Scheme.{u} := fun _ => X
  let w := genericPoint W
  obtain ⟨⟨i, x⟩, hx⟩ := (sigmaMk F).surjective (t w)
  have hClosed : IsClosed (Set.range (Sigma.ι F i)) := by
    have h : (Sigma.ι F i : X → (∐ F : Scheme)) = (sigmaMk F) ∘ Sigma.mk i :=
      funext fun z => (sigmaMk_mk F i z).symm
    rw [h, Set.range_comp]
    exact (sigmaMk F).isClosedMap _ isClosed_range_sigmaMk
  have hPoint : w ∈ t ⁻¹' Set.range (Sigma.ι F i) := ⟨x, (sigmaMk_mk F i x).symm.trans hx⟩
  have hAll : Set.univ ⊆ t ⁻¹' Set.range (Sigma.ι F i) := by
    rw [← (genericPoint_spec W).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hPoint) (hClosed.preimage t.continuous)
  apply existsUnique_splitCoverLabelOfRange I t w i
  rintro _ ⟨y, rfl⟩
  exact hAll (Set.mem_univ y)

end Uniruledness.AbelianCover
