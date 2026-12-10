import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Labels of a field-valued lift into a split cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from a one-point scheme to a coproduct of copies of X
lands in a unique copy, and its projection to X determines its map there. -/
theorem existsUnique_splitCoverPointLabel {W X : Scheme.{u}} [Unique W]
    (I : Type u) (t : W ⟶ ∐ fun _ : I => X) :
    ∃! i : I, t =
      (t ≫ Sigma.desc (fun _ : I => 𝟙 X)) ≫ Sigma.ι (fun _ : I => X) i := by
  let F : I → Scheme.{u} := fun _ => X
  let w : W := default
  obtain ⟨i, x, hx⟩ : ∃ (i : I) (x : X), Sigma.ι F i x = t w := by
    obtain ⟨⟨i, x⟩, hx⟩ := (sigmaMk F).surjective (t w)
    exact ⟨i, x, (sigmaMk_mk F i x).symm.trans hx⟩
  have hRange : Set.range t ⊆ Set.range (Sigma.ι F i) := by
    rintro _ ⟨y, rfl⟩
    have hy : y = w := Subsingleton.elim _ _
    exact ⟨x, hx.trans (congrArg t hy).symm⟩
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

end Uniruledness.AbelianCover
